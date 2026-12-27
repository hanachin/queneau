# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/mri/message_fixtures'
require_relative '../tool/flow_check/experiments/site_inventory'

# This experiment uses the development binary and the pinned MRI sources.
class LeanCompositionTest < RepoTest
  CHECK = File.expand_path('../tool/flow_check/.lake/build/bin/composition-check', __dir__)
  LAWS = %w[exception-construction string-concatenation string:arg].freeze
  COPS = %w[Style/StringConcatenation Style/RaiseArgs].freeze
  OLD = 'raise ArgumentError.new("IPv4 address with invalid value: " + arg)'
  NEW = <<~'RUBY'.chomp
    raise ArgumentError, "IPv4 address with invalid value: #{arg}"
  RUBY

  def source(expr)
    <<~RUBY
      # frozen_string_literal: true
      def self.create(arg)
        #{expr}
      end
    RUBY
  end

  def check(before, after, laws: LAWS, corrupt: false)
    Dir.mktmpdir do |dir|
      paths = [before, after].each_with_index.map do |text, i|
        body = RubyVM::InstructionSequence.compile_prism(text, 'lib/resolv.rb', 'lib/resolv.rb', 1,
                                                         specialized_instruction: false)
        path = File.join(dir, "#{i}.#{body.source_hash}")
        File.binwrite(path, body.to_binary)
        File.truncate(path, 50) if corrupt && i == 1
        path
      end
      out, err, status = Open3.capture3(CHECK, *paths, *laws)
      assert status.success?, err
      JSON.parse(out)
    end
  end

  def test_two_actual_corrections_in_isolation_and_in_resolv
    inspector = Queneau::Inspector.new(COPS)
    corrected = COPS.reduce(source(OLD)) do |text, cop|
      batch = inspector.propose('example.rb', text, cop)
      assert_equal 1, batch.pending
      batch.text
    end
    assert_equal source(NEW), corrected
    small = check(source(OLD), corrected)
    assert_equal [1, 0, 7, 9], small.values_at('body', 'start', 'before', 'after')

    path = ENV.fetch('RESOLV_SOURCE') { File.join(RbConfig::CONFIG.fetch('rubylibdir'), 'resolv.rb') }
    original = File.read(path)
    assert_equal 1, original.scan(OLD).size
    full = check(original, original.sub(OLD, NEW))
    assert_equal 'Composition.binary_sound', full.fetch('conditional')
    assert_equal [78, 68, 7, 9], full.values_at('body', 'start', 'before', 'after')
  end

  def test_real_corrections_used_for_the_message_protocol
    project({ 'create.rb' => MessageFixtures::BEFORE }) do
      inspector = Queneau::Inspector.new(COPS)
      after = COPS.reduce(MessageFixtures::BEFORE) do |text, cop|
        batch = inspector.propose('create.rb', text, cop)
        assert_equal 1, batch.pending
        batch.text
      end
      assert_equal MessageFixtures::AFTER, after
    end
  end

  def test_inventory_distinguishes_local_checks_from_the_single_site_proof
    one = source(OLD)
    two = one + one.sub('create', 'other')
    project({ 'one.rb' => one, 'two.rb' => two, 'equal.rb' => "x = 1\n" }) do
      File.write('one.rb', source(NEW))
      File.write('two.rb', two.gsub(OLD) { NEW })
      File.write('equal.rb', "x = (1)\n")
      git('commit', '-qam', 'edit')

      files = SiteInventory.new(Dir.pwd, LAWS.join(',')).run.fetch(:files)
      assert_equal({ matched_by: 'prism_iseq' }, files.fetch('equal.rb'))
      assert files.fetch('one.rb').fetch(:composition)
      refute files.fetch('two.rb').fetch(:composition)
      bodies = files.fetch('two.rb').fetch(:bodies)
      assert_equal([1, 2], bodies.map { |body| body.fetch(:index) })
      bodies.each do |body|
        assert_equal %w[string-concatenation exception-construction], body.fetch(:rules)
        assert_equal 1, body.fetch(:nested)
        entry = body.fetch(:entry)
        assert_equal 'Site.Exec.Stack.Context.Scheme.binary', entry.fetch(:theorem)
        assert_equal [body.fetch(:index)], entry.fetch(:scope)
        text, exception = entry.fetch(:claims)
        assert_equal 'string-concatenation', text.fetch(:contract)
        assert_equal({ argument: 0, slot: 0 }, text.fetch(:input))
        refute text.fetch(:temporary)
        assert_equal 'exception-construction', exception.fetch(:contract)
        assert_equal 'ArgumentError', exception.fetch(:class)
        assert_operator exception.fetch(:lookup_pc), :<, text.fetch(:pc)
        assert_operator text.fetch(:pc), :<, exception.fetch(:pc)
      end
      assert_raises(Queneau::Error) { SiteInventory.new(Dir.pwd, 'exception-construction').run }
    end
  end

  def test_reject_missing_laws_different_operands_and_unrelated_changes
    left = source(OLD)
    right = source(NEW)
    LAWS.each { |name| assert_nil check(left, right, laws: LAWS - [name]) }
    assert_nil check(left, right.sub('invalid', 'different'))
    assert_nil check(left, right.sub('ArgumentError', 'TypeError'))
    assert_nil check(left, right.sub('arg}', 'other}'))
    assert_nil check(left, right.sub('raise', 'fail'))
    assert_nil check(left, "#{right}warn 'added'\n")
    assert_nil check(left, right, corrupt: true)
    assert_nil check(source("#{OLD} rescue nil"), source("#{NEW} rescue nil"))
    assert_nil check(source("warn 'a'\n#{OLD}"), source("warn 'b'\n#{NEW}"))
  end

  # Only run the two fixed, reviewed snippets, never code read from a file.
  def observe(expr, arg, error = ArgumentError)
    mod = Module.new
    mod.const_set(:ArgumentError, error)
    mod.module_eval(source(expr), 'example.rb', 1)
    mod.create(arg)
    flunk 'expected an exception'
  rescue StandardError => e
    [e.class, e.message, e.message.encoding, e.cause]
  end

  def test_same_exception_and_failure_during_conversion
    assert_equal observe(OLD, '256.0.0.1'), observe(NEW, '256.0.0.1')
    [OLD, NEW].each do |expr|
      log = []
      arg = Object.new
      %i[to_s to_str].each do |name|
        arg.define_singleton_method(name) do
          log << :conversion
          raise 'conversion failed'
        end
      end
      error = Class.new(ArgumentError) { define_method(:initialize) { |_| log << :constructed } }
      assert_equal [RuntimeError, 'conversion failed'], observe(expr, arg, error).first(2)
      assert_equal [:conversion], log
    end
  end

  def test_constructor_failure_keeps_both_effects_in_order
    [OLD, NEW].each do |expr|
      log = []
      arg = Object.new
      %i[to_s to_str].each do |name|
        arg.define_singleton_method(name) do
          log << :converted
          'value'
        end
      end
      error = Class.new(ArgumentError) do
        define_method(:initialize) do |message|
          log << message
          raise 'constructor failed'
        end
        define_method(:exception) { log << :unexpected }
      end
      assert_equal [RuntimeError, 'constructor failed'], observe(expr, arg, error).first(2)
      assert_equal [:converted, 'IPv4 address with invalid value: value'], log
    end
  end

  def test_instance_exception_can_have_an_effect
    log = []
    error = Class.new(ArgumentError) do
      define_method(:exception) do
        log << :instance
        self
      end
    end
    old = observe(OLD, 'value', error)
    assert_equal [:instance], log
    log.clear
    assert_equal old, observe(NEW, 'value', error)
    assert_empty log
  end
end
