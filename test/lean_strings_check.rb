# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/experiments/strings'

# Run after building the development executables. Only fixed test snippets
# are executed here. The audit never evaluates any of its input files.
class LeanStringsTest < Minitest::Test
  INTERPOLATED = "\"\#{1}\""
  LITERAL = '"1"'

  def test_explicit_sends_need_builtin_dispatch_even_for_literal_receivers
    pairs = [
      ["'abc'.to_s", "'abc'"], ["'abc'&.to_s", "'abc'"],
      ["'abc'.to_s.upcase", "'abc'.upcase"], ["'abc'&.to_s.upcase", "'abc'.upcase"]
    ]
    rows = audit(pairs)
    assert_equal pairs.size, rows.size
    rows.each do |row|
      assert_equal 'ISeq', row[:status]
      StringAudit::MODES.each_key { |key| assert row[key][:conditional] }
    end
  end

  def test_check_rejects_unmatched_bytes_following_call_arguments_and_other_receivers
    pairs = [
      ["'abc'.to_s", "'xyz'"], ["'a'.to_s.upcase", "'a'.downcase"],
      ["'a'.to_s(1)", "'a'"], ["'a'.to_s; foo", "'a'"],
      ['value.to_s', 'value'], ['value.to_s.to_s', 'value.to_s'],
      ["String.new('a').to_s", "String.new('a')"]
    ]
    rows = audit(pairs)
    assert_equal pairs.size, rows.size
    rows.each do |row|
      StringAudit::MODES.each_key { |key| refute row[key][:conditional] }
    end
  end

  def test_lean_reports_distinct_modes_for_the_same_bytes
    rows = audit([[INTERPOLATED, LITERAL], ["x = #{INTERPOLATED}", "x = #{LITERAL}"]])
    assert_equal 2, rows.size
    rows.each do |row|
      assert_equal [{ 'Integer' => 1 }, {}], row[:sites]
      assert_equal %w[mutable chilled], row[:default][:output]
      assert_equal %w[mutable frozen], row[:frozen][:output]
      assert_equal %w[mutable mutable], row[:mutable][:output]
      StringAudit::MODES.each_key { |key| refute row[key][:conditional] }
    end
  end

  def test_mri_reuse_and_mutation
    StringAudit::MODES.each_value do |mode|
      [INTERPOLATED, LITERAL].each do |source|
        body = RubyVM::InstructionSequence.compile_prism(source, 'a.rb', 'a.rb', 1, { frozen_string_literal: mode })
        value = body.eval
        shared = mode == true && source == LITERAL
        assert_equal shared, value.frozen?
        assert_equal shared, value.equal?(body.eval)
        assert_same value, value.to_s
        assert_raises(FrozenError) { value << '!' } if shared
      end
    end
  end

  def test_only_the_chilled_literal_warns_on_append
    [INTERPOLATED, LITERAL].each do |source|
      code = "s = #{source}; s << '!'; print s"
      out, err, status = Open3.capture3(RbConfig.ruby, '-W:deprecated', '-e', code)
      assert status.success?, err
      assert_equal '1!', out
      assert_equal source == LITERAL, err.include?('literal string will be frozen')
    end
  end

  def test_interpolation_bypasses_method_dispatch_for_an_existing_string
    value = String.new('sample')
    calls = []
    trace = TracePoint.new(:c_call) do |event|
      calls << event.method_id if event.self.equal?(value) && event.method_id == :to_s
    end
    trace.enable { value.to_s }
    assert_equal [:to_s], calls
    calls.clear
    trace.enable { assert_equal 'value=sample', "value=#{value}" }
    assert_empty calls
  end

  def test_interpolation_and_explicit_dispatch_differ_for_a_string_subclass
    klass = Class.new(String)
    value = klass.new('original').freeze
    copy = value.to_s
    refute_same value, copy
    refute_predicate copy, :frozen?
    klass.define_method(:to_s) { 'overridden' }
    assert_equal 'overridden', value.to_s
    assert_equal 'value=original', "value=#{value}"
  end

  private

  def audit(pairs)
    Dir.mktmpdir do |dir|
      file = File.join(dir, 'fixtures.jsonl')
      File.open(file, 'w') do |io|
        pairs.each { |versions| io.puts JSON.generate(cop: 'fixture', safe: true, versions: versions) }
      end
      StringAudit::Survey.new(dir).run([file])
    end
  end
end
