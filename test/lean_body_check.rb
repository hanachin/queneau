# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/experiments/site_inventory'
require_relative '../tool/flow_check/mri/frame_fixtures'
require_relative '../tool/flow_check/mri/factory_fixtures'
require_relative '../tool/flow_check/mri/predicates'
require_relative '../tool/flow_check/mri/aliases'
require_relative '../tool/flow_check/mri/moved'
require_relative '../tool/flow_check/mri/ordering'
require_relative '../tool/flow_check/mri/ordered_arguments'
require_relative '../tool/flow_check/mri/prepared'
require_relative '../tool/flow_check/mri/filters'
require_relative '../tool/flow_check/mri/read_chain'
require_relative '../tool/flow_check/mri/retained_call'
require_relative '../tool/flow_check/mri/redirected_tests'
require_relative '../tool/flow_check/mri/array_offsets'
require_relative '../tool/flow_check/mri/interpolation'
require_relative '../tool/flow_check/mri/copied_suffix'
require_relative '../tool/flow_check/mri/forward_jumps'
require_relative '../tool/flow_check/mri/local_states'
require_relative '../tool/flow_check/mri/branch_polls'
require_relative '../tool/flow_check/mri/branch_choices'
require_relative '../tool/flow_check/mri/boolean_results'
require_relative '../tool/flow_check/mri/boolean_paths'
require_relative '../tool/flow_check/mri/nil_choices'
require_relative '../tool/flow_check/mri/nil_dispatch'
require_relative '../tool/flow_check/mri/guarded_dispatch'
require_relative '../tool/flow_check/mri/nil_predicates'
require_relative '../tool/flow_check/mri/suspended_reads'
require_relative '../tool/flow_check/mri/shared_tail'
require_relative '../tool/flow_check/mri/optional_inputs'
require_relative '../tool/flow_check/mri/value_paths'
require_relative '../tool/flow_check/mri/dispatch_values'
require_relative '../tool/flow_check/mri/indexed_reads'
require_relative '../tool/flow_check/mri/lexical_reads'
require_relative '../tool/cop_audit/entry_report'

# Exercise the production branch, including IBF compilation from actual
# RuboCop proposals. The MRI source is read and compiled, never executed.
class LeanBodyTest < RepoTest
  COP = 'Style/NumericPredicate'
  NUMBER = 'numeric-predicates'
  LAWS = [NUMBER, 'number:n', 'number:@addr', 'number:addr', 'number:prefixlen'].freeze

  def test_entry_report_groups_identical_modes_and_rechecks_dependencies
    rows = [
      ['Lint/RedundantTypeConversion', '42.to_i'],
      ['Style/YodaCondition', '2 == foo(1 == bar)'],
      ['Style/YodaCondition', '2 == foo(1 == bar)'],
      ['Style/PreferredHashMethods', 'o.has_value?(o)'],
      ['Style/SafeNavigation', 'foo && foo.run']
    ].map.with_index { |(cop, text), id| JSON.generate(id: id, cop: cop, versions: ["#{text}\n"]) }
    laws = %w[identity:Integer:to_i integer-order:foo integer-order:bar pure:foo truthy:foo non-nil:unrelated]
    project({ 'specs.jsonl' => rows.join("\n") }) do
      data = CopAudit::EntryReport.new(laws).run(['specs.jsonl'], 'example.rb')
      assert_equal 1, data.dig(:summary, :safe_mode, :added)
      assert_equal 4, data.dig(:summary, :all_mode, :pairs)
      assert_equal 3, data.dig(:summary, :all_mode, :with_entries)
      assert_equal 3, data.dig(:summary, :all_mode, :sufficient)
      # RuboCop --only forces pending cops. The selector respects NewCops: disable.
      assert_equal 2, data.dig(:summary, :all_mode, :reproduced)
      literal, nested, repeated = data.fetch(:changes)
      assert_equal %i[safe_mode all_mode], literal.fetch(:modes)
      assert_equal 0, literal.dig(:selection, :attempts)
      refute literal.dig(:selection, :reproduced)
      assert_equal 'unchanged', literal.dig(:selection, :status)
      assert_equal 1, repeated.dig(:selection, :accepted)
      assert_equal ['identity:Integer:to_i'], literal.fetch(:dependencies)
      assert_equal [:all_mode], nested.fetch(:modes)
      assert_equal %w[integer-order:foo integer-order:bar], nested.fetch(:dependencies)
      assert_equal(%w[ISeq ISeq prism_integer_order], nested.fetch(:trials).map { |row| row[:decision] })
      assert_empty nested.fetch(:smaller)
      assert_includes repeated.fetch(:alternatives), %w[pure:foo non-false:foo]
      refute_includes repeated.fetch(:alternatives), %w[pure:foo non-nil:foo]
    end
  end

  def test_numeric_branches_and_actual_rescue_and_ensure_children
    path = ENV.fetch('IPADDR_SOURCE') { File.join(RbConfig::CONFIG.fetch('rubylibdir'), 'ipaddr.rb') }
    files = { 'ipaddr.rb' => File.read(path), 'frames.rb' => FrameFixtures::BEFORE }
    project(files) do
      inspector = Queneau::Inspector.new([COP])
      files.each do |name, text|
        batch = inspector.propose(name, text, COP)
        assert_equal(name == 'ipaddr.rb' ? 6 : 7, batch.pending)
        File.write(name, batch.text)
      end
      assert_equal FrameFixtures::AFTER, File.read('frames.rb')
      git('commit', '-qam', 'numeric predicates')
      report = SiteInventory.new(Dir.pwd, LAWS.join(',')).run.fetch(:files)
      report.each_value do |row|
        assert_equal 'prism_numeric_predicates', row.fetch(:matched_by)
        assert_equal 'Site.Exec.Stack.binary', row.fetch(:conditional)
        assert_equal 'Site.Exec.Stack.Local.binary', row.fetch(:sources)
        assert_includes row.fetch(:observes), 'poll-inputs'
        assert_includes row.fetch(:observes), 'divergence'
      end
      check_ipaddr(report.fetch('ipaddr.rb').fetch(:bodies))
      check_handlers(report.fetch('frames.rb').fetch(:bodies))
      verify = %w[--verify=all HEAD^..HEAD -j1]
      binary = "--lean=#{SiteInventory::CHECKER}"
      assert_equal 'verified', cli(binary, "--assume=#{LAWS.join(',')}", *verify).first.fetch(:event)
      LAWS.each do |law|
        args = law == NUMBER ? [] : ["--assume=#{(LAWS - [law]).join(',')}"]
        assert_includes cli(binary, *args, *verify, exit_code: 2), 'verification failed'
      end
    end
  end

  def test_calls_across_changed_methods_and_rescue
    project({ 'calls.rb' => FrameFixtures::CALLS }) do
      batch = Queneau::Inspector.new([COP]).propose('calls.rb', FrameFixtures::CALLS, COP)
      assert_equal 10, batch.pending
      assert_equal FrameFixtures::EDITED_CALLS, batch.text
      File.write('calls.rb', batch.text)
      git('commit', '-qam', 'recursive predicates')
      laws = [NUMBER, 'number:n', 'number:depth']
      report = SiteInventory.new(Dir.pwd, laws.join(',')).run.fetch(:files).fetch('calls.rb')
      assert_equal 'Site.Exec.Stack.binary', report.fetch(:conditional)
      bodies = report.fetch(:bodies)
      assert_equal 5, bodies.size
      expected = { 'check' => 5, 'drive' => 2, 'rescue in check' => 2, 'ensure in check' => 1, 'rescue in drive' => 1 }
      assert_equal(expected, bodies.to_h { |row| [row.fetch(:label), row.fetch(:on_each_visit).size] })
      verify = ["--lean=#{SiteInventory::CHECKER}", '--verify=all', 'HEAD^..HEAD', '-j1']
      assert_equal 'verified', cli("--assume=#{laws.join(',')}", *verify).first.fetch(:event)
      assert_includes cli("--assume=#{laws.take(2).join(',')}", *verify, exit_code: 2), 'verification failed'
    end
  end

  def test_the_dynamic_operand_can_observe_an_unfrozen_prefix
    # Only the two fixed snippets below are executed. A fresh process has
    # no other mutable copies of the marker left over from an earlier run.
    before = <<~RUBY
      # frozen_string_literal: false
      PREFIX = 'tagged literal 83440957 '.freeze
      class Probe
        def tr(*)
          seen = ObjectSpace.each_object(String).any? { |s| !s.frozen? && s == PREFIX }
          seen ? 'seen' : 'missing'
        end
      end
      def value(x)
        'tagged literal 83440957 ' + x.tr(':', ' ')
      end
      GC.start
      p value(Probe.new)
    RUBY
    original = "'tagged literal 83440957 ' + x.tr(':', ' ')"
    after = before.sub(original, %q("tagged literal 83440957 #{x.tr(':', ' ')}"))
    { before => 'seen', after => 'missing' }.each do |source, status|
      out, err, child = Open3.capture3({ 'RUBYOPT' => nil }, RbConfig.ruby, '--disable-gems', '-e', source)
      assert_predicate child, :success?, err
      assert_equal "tagged literal 83440957 #{status}".inspect, out.chomp
    end

    cop = 'Style/StringConcatenation'
    project({ 'copy.rb' => before }) do
      assert_equal after, Queneau::Inspector.new([cop]).propose('copy.rb', before, cop).text
      check = ['--diff', '-j1', '--only', cop]
      assert_empty cli(*check)
      assert_empty cli("--lean=#{SiteInventory::CHECKER}", *check)
      File.write('copy.rb', after)
      git('commit', '-qam', 'mutable prefix')
      row = SiteInventory.new(Dir.pwd, 'string-concatenation').run.fetch(:files).fetch('copy.rb')
      claim = row.fetch(:bodies).fetch(0).fetch(:entry).fetch(:claims).fetch(0)
      assert claim.fetch(:copied)
      refute claim.fetch(:temporary)
      assert_equal 'tr', claim.dig(:input, :subject)
      assert_equal %w[getlocal_WC_0 dupstring dupstring send], claim.fetch(:protected)
    end
  end

  def test_string_copies_on_either_side_of_a_call
    before = CopiedSuffix::SOURCE
    after = CopiedSuffix::TARGET
    project({ 'copy.rb' => before, 'frozen.rb' => before.sub('false', 'true') }) do
      base = ["--lean=#{SiteInventory::CHECKER}", '--sources=iseq,flow,guards', '-j1']
      cop = ['--only', 'Style/StringConcatenation']
      assert_empty cli(*base, *cop, '--diff')
      law = '--assume=string-concatenation'
      cli(*base, *cop, law, '--commit=all')
      assert_equal after, File.read('copy.rb')
      assert_equal after.sub('false', 'true'), File.read('frozen.rb')
      verify = [*base, '--verify=all', 'HEAD^..HEAD']
      assert_equal %w[copy.rb frozen.rb], cli(*verify, law).fetch(0).fetch(:paths)
      assert_includes cli(*verify, exit_code: 2), 'verification failed'
      inventory = SiteInventory.new(Dir.pwd, 'string-concatenation', sources: 'iseq,flow,guards')
      files = inventory.run(require_entries: true).fetch(:files)
      files.each do |path, row|
        copies = path == 'copy.rb'
        assert_equal(%w[wrapped elements], row.fetch(:bodies).map { |body| body[:label] })
        row.fetch(:bodies).each do |body|
          claim = body.fetch(:entry).fetch(:claims).fetch(0)
          assert_equal copies, claim.fetch(:copied)
          assert_equal copies, claim.fetch(:copied_suffix, false)
          assert claim.fetch(:temporary)
          wrapped = body.fetch(:label) == 'wrapped'
          assert_equal wrapped ? 'to_s' : 'join', claim.dig(:input, :subject)
          steps = wrapped ? %w[getlocal_WC_0 send] : %w[getinstancevariable dupstring send]
          assert_equal copies ? steps : [], claim.fetch(:protected)
        end
      end
      File.write('copy.rb', after.sub('}]', '})'))
      git('commit', '-qam', 'change only the final literal')
      assert_includes cli(*base, law, '--verify=all', 'HEAD~2..HEAD', exit_code: 2), 'verification failed'
    end
  end

  def test_raising_while_observing_the_second_string_addition
    trace = <<~RUBY
      trace = TracePoint.new(:c_call) do |event|
        next unless event.defined_class == String && event.method_id == :+
        raise IOError if event.self == 'start[42'
      end
      p CopiedSuffix.new.wrapped(42)
      begin
        p trace.enable { CopiedSuffix.new.wrapped(42) }
      rescue IOError
        puts 'interrupted'
      end
    RUBY
    [CopiedSuffix::SOURCE, CopiedSuffix::TARGET].zip(['interrupted', '"start[42]"']) do |program, result|
      source = program + trace
      out, err, child = Open3.capture3({ 'RUBYOPT' => nil }, RbConfig.ruby, '--disable-gems', '-e', source)
      assert_predicate child, :success?, err
      assert_equal ['"start[42]"', result], out.lines(chomp: true)
    end
  end

  def test_the_second_argument_uses_the_intermediate_state_and_the_original_slot
    before, after = OrderedArguments::PAIR.map { |expr| OrderedArguments.definition(expr) }
    names = %w[combine first_value count]
    laws = names.map { |name| "integer-order:#{name}" }
    project({ 'nested.rb' => before }) do
      base = ["--lean=#{SiteInventory::CHECKER}", '-j1']
      cli(*base, '--commit=all', '--only', 'Style/YodaCondition', "--assume=#{laws.join(',')}")
      assert_equal after, File.read('nested.rb')
      verify = [*base, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      files = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      body = files.fetch('nested.rb').fetch(:bodies).find { |row| row[:label] == 'probe' }
      assert_equal 2, body.fetch(:nested)
      assert_equal laws, body.dig(:on_each_visit, 0, :requires)
      claim = body.dig(:entry, :claims, 0)
      assert_equal [0], claim.fetch(:entry_slots)
      assert_equal 'combine', claim.dig(:input, :subject)
      first, second = claim.fetch(:nested)
      assert_equal 'first_value', first.dig(:input, :subject)
      assert_equal 0, second.dig(:input, :argument)
      assert_equal %w[putself putself send putobject_INT2FIX_1_ send], second.fetch(:earlier)
    end
  end

  def test_integer_comparisons_from_an_argument_a_send_and_an_assignment
    before = OrderedOperand.definition(OrderedOperand.expressions(:lt).first) + <<~RUBY
      def from_arg(mon)
        12 < mon
      end

      def stored(list)
        count = list.length
        1 < count
      end
    RUBY
    after = before.sub('12 < operand', 'operand > 12').sub('12 < mon', 'mon > 12').sub('1 < count', 'count > 1')
    laws = %w[integer-order:operand integer-order:mon integer-order:count]
    project({ 'order.rb' => before }) do
      flags = ["--lean=#{SiteInventory::CHECKER}", '-j1']
      cli(*flags, '--only', 'Style/YodaCondition', '--commit=all', "--assume=#{laws.join(',')}")
      assert_equal after, File.read('order.rb')
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files).fetch('order.rb')
      bodies = row.fetch(:bodies)
      required = bodies.flat_map { |body| body[:on_each_visit].flat_map { |c| c[:requires] } }
      assert_equal laws.sort, required.sort
      claims = bodies.to_h { |body| [body[:label], body.dig(:entry, :claims, 0)] }
      assert_equal 'operand', claims.dig('probe', :input, :subject)
      assert_equal 0, claims.dig('from_arg', :input, :argument)
      assert_equal 'length', claims.dig('stored', :input, :assignments, 0, :source, :subject)
      assert_equal ['integer-order'], claims.values.map { |claim| claim[:contract] }.uniq
      assert_equal [12, '<', '>'], claims.fetch('probe').values_at(:literal, :comparison, :flipped)
    end
  end

  def test_moving_an_empty_literal_preserves_the_operand_and_tracks_the_later_read
    before, after = MovedOperand::PAIR.map { |expr| MovedOperand.definition(expr) }
    laws = %w[string-concatenation utf8:operand utf8:r]
    project({ 'suffix.rb' => before }) do
      cop = 'Style/StringConcatenation'
      assert_equal after, Queneau::Inspector.new([cop]).propose('suffix.rb', before, cop).text
      base = ["--lean=#{SiteInventory::CHECKER}", '-j1']
      run = [*base, '--only', cop]
      assert_empty cli(*run, '--diff', "--assume=#{laws.first(2).join(',')}")
      cli(*run, '--commit=all', "--assume=#{laws.join(',')}")
      assert_equal after, File.read('suffix.rb')
      verify = [*base, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      assert_includes cli(*verify, "--assume=#{laws.values_at(0, 2).join(',')}", exit_code: 2),
                      'verification failed'
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files).fetch('suffix.rb')
      claim = row.fetch(:bodies).find { |body| body[:label] == 'probe' }.dig(:entry, :claims, 0)
      assert claim.fetch(:trailing)
      assert claim.fetch(:temporary)
      refute claim.fetch(:copied)
      assert_equal 'operand', claim.dig(:input, :subject)
      assert_equal %w[putself putself send send], claim.fetch(:protected)
      assert_equal 0, claim.dig(:following, :argument)
      assert_equal [1], claim.fetch(:entry_slots)
    end
  end

  def test_which_mri_poll_inputs_survive_predicate_comparison
    options = Queneau::ComparisonOptions.new
    OptionParser.new { |parser| options.register(parser) }.parse(%w[--lean])
    laws = %w[nil-comparison boolean-negation]
    {
      [] => [:accepted], ['non-false:call'] => %i[accepted non_false],
      ['non-nil:call'] => %i[accepted non_nil], ['truthy:call'] => %i[accepted non_nil non_false]
    }.each do |extra, accepted|
      Queneau::VerificationPool.open(1, lean: SiteInventory::CHECKER, assume: laws + extra) do |pool|
        results = pool.map(PredicateFixtures::PAIRS.to_a) do |(name, versions), worker|
          original, revised = versions.map { |condition| PredicateFixtures.source(condition) }
          result = worker.verifier(original, 'probe.rb', **options.policy).compare(revised)
          [name, result.matched_by || result.reason]
        end
        results.each do |name, reason|
          assert_equal(accepted.include?(name) ? 'prism_combined' : 'ISeq', reason, [extra, name].inspect)
        end
      end
    end
  end

  def test_postcondition_must_match_each_call_in_the_final_pair
    before = <<~RUBY
      def probe(source)
        !!source.call
      rescue ArgumentError
        !!recover
      ensure
        release
      end
    RUBY
    after = before.sub('!!source.call', '!source.call.nil?').sub('!!recover', '!recover.nil?')
    config = "#{CONFIG}\nStyle/DoubleNegation:\n  EnforcedStyle: forbidden\n"
    project({ 'probe.rb' => before }, config: config) do
      binary = "--lean=#{SiteInventory::CHECKER}"
      laws = %w[nil-comparison boolean-negation non-false:call non-false:recover]
      only = '--only=Style/DoubleNegation'
      cli('--commit=all', binary, '-j1', only, "--assume=#{laws.join(',')}")
      assert_equal after, File.read('probe.rb')
      verify = [binary, '--verify=all', 'HEAD^..HEAD', '-j1']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      file = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'probe.rb')
      assert_equal 'Site.Exec.Stack.Uniform.binary', file.fetch(:uniform)
      assert_nil file.fetch(:ordinary)
      assert_equal 'Site.Exec.Stack.Getters.binary', file.fetch(:getters)
      claims = file.fetch(:bodies).find { |r| r[:label] == 'probe' }.dig(:entry, :claims)
      assert_equal laws.last(2), claims.map { |c| c[:postcondition] }.sort
      assert_equal ['call'], claims.map { |c| c[:producer] }.uniq
    end
  end

  def test_predicate_uses_including_discard_and_rescue_survive_all_commit
    before = <<~RUBY
      def f(x, y = x)
        !!work
        x != nil
      rescue ArgumentError
        y == nil
      ensure
        release
      end
    RUBY
    after = before.sub('!!work', '!work.nil?').sub('x != nil', '!x.nil?').sub('y == nil', 'y.nil?')
    checks = ['-j1', "--lean=#{SiteInventory::CHECKER}"]
    laws = %w[nil-comparison boolean-negation]
    project({ 'probe.rb' => before }) do
      only = '--only=Style/DoubleNegation,Style/NilComparison,Style/NonNilCheck'
      assumption = "--assume=#{laws.join(',')}"
      assert_empty cli('--diff', *checks, only)
      cli('--commit=all', *checks, only, assumption)
      assert_equal after, File.read('probe.rb')
      assert_equal '2', git('rev-list', '--count', 'HEAD')
      verify = [*checks, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, assumption).first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{law}", exit_code: 2), 'verification failed'
      end
      result = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true)
      row = result.fetch(:files).fetch('probe.rb')
      assert_equal 'prism_combined', row.fetch(:matched_by)
      assert_equal 'Site.Exec.Stack.Uniform.binary', row.fetch(:uniform)
      assert_equal 'Site.Exec.Stack.Standard.binary', row.fetch(:ordinary)
      assert_equal 'Site.Exec.Stack.Getters.binary', row.fetch(:getters)
      parent = row.fetch(:bodies).find { |item| item.fetch(:label) == 'f' }
      claims = parent.dig(:entry, :claims)
      assert_equal %w[discard value value], claims.map { |c| c.fetch(:use) }.sort
      assert_equal %w[! !], claims.find { |c| c[:use] == 'discard' }.fetch(:left)
      assert_equal %w[predicates], claims.map { |c| c[:contract] }.uniq
      assert_equal 2, claims.map { |c| c[:body] }.uniq.size
    end
  end

  def test_all_literal_sends_in_the_mri_alias_matrix
    options = Queneau::ComparisonOptions.new
    OptionParser.new { |parser| options.register(parser) }.parse(%w[--lean])
    names = AliasFixtures::NAMES.join(':')
    matrix = AliasFixtures.samples.map { |type, versions| [type.name, versions] }
    AliasFixtures::RECEIVERS.values.uniq.each do |type|
      law = "method-alias:#{type.name}:#{names}"
      Queneau::VerificationPool.open(1, lean: SiteInventory::CHECKER, assume: [law]) do |pool|
        rows = pool.map(matrix) do |(actual, (before, after)), worker|
          check = worker.verifier(before, 'probe.rb', **options.policy).compare(after)
          [actual, before, check.matched_by || check.reason]
        end
        rows.each do |actual, before, reason|
          assert_equal(actual == type.name ? 'prism_method_alias' : 'ISeq', reason, [law, before].inspect)
        end
      end
    end
  end

  def test_more_than_128_replacements_share_one_verification
    before = "1.days\n" * 202
    after = "1.day\n" * 202
    project({ 'many.rb' => before }) do
      File.write('many.rb', after)
      git('commit', '-qam', 'many aliases')
      args = ["--lean=#{SiteInventory::CHECKER}", '--verify=all', 'HEAD^..HEAD', '-j1',
              '--assume=method-alias:Integer:days:day']
      assert_equal 'verified', cli(*args).first.fetch(:event)
      File.write('many.rb', after.sub(/1\.day\n\z/, "2.day\n"))
      git('commit', '--amend', '--no-edit', '-qa')
      assert_includes cli(*args, exit_code: 2), 'verification failed'
    end
  end

  def test_short_circuit_conditions_and_entry_arguments_survive_a_commit
    before = <<~RUBY
      def read(x, spare)
        x && x.perform
      rescue Problem
        spare
      ensure
        cleanup
      end

      def work
        @data && @data.perform
      end

      def query
        source && source.perform
      end
    RUBY
    after = before.gsub(/(x|@data|source) && \1\./, '\1&.')
    laws = %w[non-false:local:x pure:@data non-false:@data pure:source non-false:source]
    checks = ['-j1', "--lean=#{SiteInventory::CHECKER}"]
    project({ 'probe.rb' => before }) do
      only = '--only=Style/SafeNavigation'
      assert_empty cli('--diff', *checks, only)
      cli('--commit=all', *checks, only, "--assume=#{laws.join(',')}")
      assert_equal after, File.read('probe.rb')
      verify = [*checks, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'probe.rb')
      refute row.fetch(:uniform)
      claims = row.fetch(:bodies).filter_map { |b| b.dig(:entry, :claims) }.flatten
      assert_equal ['@data', 'local:x', 'source'], claims.map { |c| c.fetch(:non_false) }.sort
      local = claims.find { |c| c.fetch(:non_false) == 'local:x' }
      assert_empty local.fetch(:pure)
      assert_equal [1], local.fetch(:entry_slots)
      assert_equal ['@data', 'source'], claims.flat_map { |c| c.fetch(:pure) }.sort
    end
  end

  def test_safe_navigation_can_add_two_guarded_calls_without_removing_an_effect
    before = <<~RUBY
      def perform
        source && source.one.two
      rescue Problem
        recover
      ensure
        finish
      end
    RUBY
    after = before.sub('source && source.one.two', 'source&.one&.two')
    flags = ['-j1', "--lean=#{SiteInventory::CHECKER}"]
    laws = %w[pure:source non-false:source non-nil:one]
    project({ 'probe.rb' => before }) do
      only = '--only=Style/SafeNavigation'
      assert_empty cli('--diff', *flags, only, "--assume=#{laws.take(2).join(',')}")
      cli('--commit=all', *flags, only, "--assume=#{laws.join(',')}")
      assert_equal after, File.read('probe.rb')
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'probe.rb')
      assert_equal 'Site.Exec.Stack.Getters.binary', row.fetch(:getters)
      claims = row.fetch(:bodies).filter_map { |b| b.dig(:entry, :claims) }.flatten
      assert_equal %w[repeated-read return-guards], claims.map { |c| c.fetch(:contract) }.sort
      post = claims.find { |c| c[:contract] == 'return-guards' }
      assert_equal 'non-nil:one', post.fetch(:postcondition)
      assert_equal ['branchnil'], post.fetch(:right)
    end
  end

  def test_declared_global_aliases_survive_commit_and_verify_across_handlers
    source = <<~RUBY
      require 'English'
      def example
        $>.write($~.to_s)
      rescue ArgumentError
        $!
      ensure
        record($!)
      end
    RUBY
    laws = %w[global-alias:$~:$LAST_MATCH_INFO global-alias:$!:$ERROR_INFO global-alias:$>:$DEFAULT_OUTPUT]
    project({ 'example.rb' => source }) do
      checks = ['-j1', "--lean=#{SiteInventory::CHECKER}"]
      assume = "--assume=#{laws.join(',')}"
      only = '--only=Style/SpecialGlobalVars'
      assert_empty cli('--diff', *checks, only)
      cli('--commit=all', *checks, only, assume)
      expected = source.gsub('$!', '$ERROR_INFO').sub('$~', '$LAST_MATCH_INFO').sub('$>', '$DEFAULT_OUTPUT')
      assert_equal expected, File.read('example.rb')
      verify = [*checks, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, assume).first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'example.rb')
      assert_equal 'Site.Exec.Stack.Shared.binary', row.fetch(:shared)
      claims = row.fetch(:bodies).flat_map { |b| b.dig(:entry, :claims) }
      names = claims.map { |claim| claim.fetch(:names) }.uniq
      assert_equal laws.map { |v| v.split(':').drop(1) }.sort, names.sort
      assert_empty row.dig(:file_entry, :input_dependent)
    end
  end

  def test_program_name_in_a_mixed_file_does_not_require_an_unrelated_global
    laws = %w[global-alias:$a:$b program-name-alias numeric-predicates number:n]
    original = 'def f(n) = [$0, $a, n > 0]'
    project({ 'example.rb' => original }) do
      File.write('example.rb', 'def f(n) = [$PROGRAM_NAME, $b, n.positive?]')
      git('commit', '-qam', 'two reads and a numeric comparison')
      result = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true)
      calls = result.dig(:files, 'example.rb', :bodies, 0, :on_each_visit)
      assert_equal ['program-name-alias'], calls.first.fetch(:requires)
      assert_equal ['global-alias:$a:$b'], calls.fetch(1).fetch(:requires)
    end
  end

  def test_global_path_has_a_sufficient_witness_and_cannot_change_a_symbol
    laws = %w[global-alias:$a:$b global-alias:$b:$c global-alias:$a:$c]
    original = 'def f = [$a, :$a]'
    project({ 'example.rb' => original }) do
      File.write('example.rb', original.sub('$a', '$c'))
      git('commit', '-qam', 'read through an alias')
      record = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true)
      needs = record.dig(:files, 'example.rb', :bodies, 0, :on_each_visit, 0, :requires)
      assert_equal laws.take(2), needs
      checks = ['-j1', "--lean=#{SiteInventory::CHECKER}", '--verify=all']
      verify = cli(*checks, 'HEAD^..HEAD', "--assume=#{needs.join(',')}")
      assert_equal 'verified', verify.first.fetch(:event)
      File.write('example.rb', original.gsub('$a', '$c'))
      git('commit', '-qam', 'also replace the symbol')
      failed = cli(*checks, 'HEAD~2..HEAD', "--assume=#{laws.join(',')}", exit_code: 2)
      assert_includes failed, 'verification failed'
    end
  end

  def test_trace_unpacking_to_the_actual_read_after_an_optional_shift
    before = <<~RUBY
      def check(args, shift)
        args.shift if shift
        first, *middle, n, last = *args
        [first && first.run, middle && middle.run, n > 0, last && last.run]
      end
    RUBY
    after = before.gsub(/(\w+) && \1\./, '\1&.').sub('n > 0', 'n.positive?')
    laws = %w[non-false:local:first non-false:local:middle number:n numeric-predicates non-false:local:last]
    project({ 'example.rb' => before }) do
      File.write('example.rb', after)
      git('commit', '-qam', 'use four destructured fields')
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'example.rb')
      entry = row.fetch(:bodies).first.fetch(:entry)
      assert entry.dig(:inputs, :contextual)
      assert_nil entry.dig(:inputs, :arguments)
      assert_equal 1, row.dig(:file_entry, :input_dependent).size
      sources = entry.fetch(:claims).map { |c| c.dig(:input, :assignments, 0, :source) }
      assert_equal(%w[leading rest trailing trailing], sources.map { |s| s.fetch(:kind) })
      assert_equal([0, nil, 0, 1], sources.map { |s| s.fetch(:column) })
      assert_equal([0, 0, 1, 2], sources.map { |s| s.fetch(:stack_index) })
      assert_equal ['args'], sources.map { |s| s.dig(:load, :name) }.uniq
      assert_equal 1, sources.map { |s| s.dig(:load, :pc) }.uniq.size
      assert_equal(%w[splatarray drop-leading], sources.last.dig(:load, :steps).map { |s| s.fetch(:operation) })
      verify = ['-j1', "--lean=#{SiteInventory::CHECKER}", '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      File.write('example.rb', after.sub('args.shift', 'args.pop'))
      git('commit', '-qam', 'change the preceding call')
      fail_args = [*verify.take(3), 'HEAD~2..HEAD', "--assume=#{laws.join(',')}"]
      assert_includes cli(*fail_args, exit_code: 2), 'verification failed'
    end
  end

  def test_type_conversion_requires_the_result_and_identity_again_at_verification
    before = <<~RUBY
      def read(x)
        [x.to_i.to_i, [record].to_a]
      rescue ArgumentError
        42.to_i
      ensure
        cleanup
      end
    RUBY
    laws = %w[returns:to_i:Integer identity:Integer:to_i identity:Array:to_a]
    checks = ['-j1', "--lean=#{SiteInventory::CHECKER}"]
    cop = 'Lint/RedundantTypeConversion'
    project({ 'read.rb' => before }, config: "#{CONFIG}#{cop}:\n  Enabled: true\n") do
      assume = "--assume=#{laws.join(',')}"
      assert_empty cli('--diff', *checks, "--only=#{cop}")
      cli('--commit=all', *checks, "--only=#{cop}", assume)
      assert_equal before.sub('to_i.to_i', 'to_i').sub('.to_a', '').sub('42.to_i', '42'), File.read('read.rb')
      verify = [*checks, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, assume).first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'read.rb')
      assert_equal 'prism_identity', row.fetch(:matched_by)
      assert_equal 'Site.Exec.Stack.Typed.binary', row.fetch(:typed)
      assert_empty row.dig(:file_entry, :input_dependent)
      needs = row.fetch(:bodies).flat_map { |b| b.fetch(:on_each_visit) }.map { |c| c[:requires] }
      assert_equal [laws.take(2), [laws.last], [laws[1]]], needs
      File.write('read.rb', File.read('read.rb').sub('cleanup', 'other'))
      git('commit', '-qam', 'change ensure')
      assert_includes cli(*checks, '--verify=all', 'HEAD~2..HEAD', assume, exit_code: 2), 'verification failed'
    end
  end

  def test_recheck_receiver_and_keyword_origins_across_a_whole_file
    cop = 'Lint/RedundantTypeConversion'
    before = <<~RUBY
      def read(flag, text)
        [Hash.new(flag ? load : other).to_h, ::Hash.new { |k, v| compute(k, v) }&.to_h,
         Integer(text, exception: true).to_i]
      rescue ArgumentError
        []
      ensure
        report
      end
    RUBY
    laws = %w[returns:Hash.new/1:Hash returns:::Hash.new/0/block:Hash returns:Integer/1/kw/exception=true:Integer
              identity:Hash:to_h identity:Integer:to_i]
    project({ 'read.rb' => before }, config: "#{CONFIG}#{cop}:\n  Enabled: true\n") do
      opts = ['-j1', "--lean=#{SiteInventory::CHECKER}"]
      assume = "--assume=#{laws.join(',')}"
      assert_empty cli('--diff', *opts, "--only=#{cop}")
      cli('--commit=all', *opts, "--only=#{cop}", assume)
      after = before.gsub(/&?\.to_h|\.to_i/, '')
      assert_equal after, File.read('read.rb')
      assert_includes git('log', '-1', '--format=%B'), 'returns:::Hash.new/0/block:Hash'
      verify = [*opts, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, assume).first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'read.rb')
      assert_equal 'prism_identity', row.fetch(:matched_by)
      refute row[:typed]
      claims = row.fetch(:bodies).find { |b| b.fetch(:label) == 'read' }.fetch(:entry).fetch(:claims)
      assert_equal([%w[Hash], %w[::Hash], nil], claims.map { |r| r.dig(:operands, 0, :paths) })
      assert_equal true, claims.last.dig(:operands, 0, :value, :literal)
      assert_equal 1, claims.first.dig(:operands, 0, :depth)
      refute_empty claims.first.dig(:operands, 0, :preserved_stack_at_polls)

      File.write('read.rb', after.sub('exception: true', 'exception: false'))
      git('commit', '-qam', 'change a keyword')
      assert_includes cli(*opts, '--verify=all', 'HEAD~2..HEAD', assume, exit_code: 2), 'verification failed'
    end
  end

  def test_context_keeps_actual_keywords_and_receiver_until_dispatch
    names = DispatchValues::FORMS.keys - DispatchValues::HELD
    files = names.to_h { |name| ["#{name}.rb", DispatchValues.definition(name, 0)] }
    project(files) do
      names.each { |name| File.write("#{name}.rb", DispatchValues.definition(name, 1)) }
      git('commit', '-qam', 'drop two conversions')
      args = DispatchValues::LAWS.join(',')
      checks = ['-j1', "--lean=#{SiteInventory::CHECKER}", "--assume=#{args}", '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*checks).first.fetch(:event)
      data = SiteInventory.new(Dir.pwd, args).run(require_entries: true).fetch(:files)
      claim = data.fetch('choice.rb').fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
      owner, keyword = claim.dig(:entry, :claims, 0, :operands)
      assert_equal 'Receiver', owner.fetch(:owner)
      assert_equal([3, 1], [owner, keyword].map { |input| input.fetch(:depth) })
      assert_equal true, keyword.dig(:value, :literal)
      assert_equal [[7, 2], [13, 3]], owner.fetch(:preserved_stack_at_polls).sort
      assert_equal [[7, 0], [13, 1]], keyword.fetch(:preserved_stack_at_polls).sort
      DispatchValues::HELD.each do |name|
        old, changed = [0, 1].map { |side| DispatchValues.definition(name, side) }
        File.write('value.rb', old)
        git('add', 'value.rb')
        git('commit', '-qm', 'preserve a method that violates a precondition')
        File.write('value.rb', changed)
        git('commit', '-qam', 'drop conversion without evidence')
        assert_includes cli(*checks, exit_code: 2), 'verification failed'
      end
    end
  end

  def test_named_result_can_have_effects_and_the_stack_model_requires_its_declared_type
    require_relative '../tool/flow_check/mri/identity'
    old, replacement = IdentityExample::PAIR.map { |expr| IdentityExample.definition(expr) }
    laws = %w[returns:fetch_value:Array identity:Array:to_a]
    project({ 'sample.rb' => old }) do
      File.write('sample.rb', replacement)
      git('commit', '-qam', 'omit two conversions')
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'sample.rb')
      assert_equal 'Site.Exec.Stack.Typed.binary', row.fetch(:typed)
      claims = row.fetch(:bodies).flat_map { |b| b.fetch(:on_each_visit) }
      assert_equal([laws], claims.map { |c| c[:requires] })
      assert_equal [3, 5], claims.first.fetch(:active)
    end
  end

  def test_single_family_proofs_cover_multiple_returns_and_handlers
    text = <<~RUBY
      def text(x)
        x.to_s&.strip
        'ok'.to_s
      rescue Problem
        'error'.to_s
      ensure
        record
      end
    RUBY
    calls = <<~RUBY
      def calls
        s = lstat!
        first = s && s.file?
        [first, other&.run]
      end
    RUBY
    laws = %w[string-conversion non-false:lstat! truthy:lstat! non-nil:other]
    project({ 'text.rb' => text, 'calls.rb' => calls }) do
      File.write('text.rb', text.sub('&.', '.').gsub("'.to_s", "'"))
      File.write('calls.rb', calls.sub('s && s.', 's&.').sub('other&.', 'other.'))
      git('commit', '-qam', 'simplify three conversions and two guarded calls')
      verify = ['-j1', "--lean=#{SiteInventory::CHECKER}", '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      files = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal 'prism_conversion_guards', files.dig('text.rb', :matched_by)
      assert_equal 'prism_return_guards', files.dig('calls.rb', :matched_by)
      text_sites = files.dig('text.rb', :bodies).flat_map { |b| b.fetch(:on_each_visit) }
      assert_equal 3, text_sites.length
      assert_equal [%w[string-conversion]], text_sites.map { |site| site[:requires] }.uniq
      calls_sites = files.dig('calls.rb', :bodies).flat_map { |b| b.fetch(:on_each_visit) }
      assert_equal([%w[non-false:lstat!], %w[non-nil:other]], calls_sites.map { |s| s[:requires] })
      File.write('text.rb', File.read('text.rb').sub('record', 'different'))
      git('commit', '-qam', 'change the effect in ensure')
      failed = [*verify.take(3), 'HEAD~2..HEAD', "--assume=#{laws.join(',')}"]
      assert_includes cli(*failed, exit_code: 2), 'verification failed'
    end
  end

  def test_captured_reads_follow_the_current_binding_on_every_block_entry
    args = LexicalReads::LAWS.join(',')
    sources = LexicalReads::FORMS.keys.to_h { |kind| ["#{kind}.rb", LexicalReads.definition(kind, 0)] }
    project(sources) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      cli(*flags, '--only=Style/SafeNavigation', "--assume=#{args}", '--commit=all')
      LexicalReads::FORMS.each_key do |kind|
        assert_equal LexicalReads.definition(kind, 1), File.read("#{kind}.rb")
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{args}").first.fetch(:event)
      LexicalReads::LAWS.each do |law|
        assert_includes cli(*verify, "--assume=#{law}", exit_code: 2), 'verification failed'
      end
      files = SiteInventory.new(Dir.pwd, args).run(require_entries: true).fetch(:files)
      assert_equal sources.keys.sort, files.keys.sort
      files.each_value { |file| assert_equal 'Site.Exec.Stack.Getters.binary', file.fetch(:getters) }
    end
  end

  def test_optional_arguments_only_require_the_supplied_slots_at_their_actual_entries
    sources = OptionalInputs::FORMS.keys.to_h { |kind| ["#{kind}.rb", OptionalInputs.definition(kind, 0)] }
    project(sources) do
      opts = ['-j2', "--lean=#{SiteInventory::CHECKER}", '--only=Style/NumericPredicate,Style/SafeNavigation']
      args = "#{NUMBER},number:n,non-false:local:n"
      assert_empty cli(*opts, '--diff')
      cli(*opts, "--assume=#{args}", '--commit=all')
      sources.each_key do |name|
        kind = File.basename(name, '.rb').to_sym
        side = OptionalInputs::HELD.include?(kind) ? 0 : 1
        assert_equal OptionalInputs.definition(kind, side), File.read(name), kind.to_s
      end
      verify = ['-j2', "--lean=#{SiteInventory::CHECKER}", '--verify=all', "--assume=#{args}", 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify).first.fetch(:event)
      files = SiteInventory.new(Dir.pwd, args).run(require_entries: true).fetch(:files)
      inputs = files.transform_values do |row|
        row.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }.fetch(:entry).fetch(:claims).first.fetch(:input)
      end
      zero = inputs.fetch('zero.rb')
      assert_equal [3], zero.fetch(:entry_pcs)
      assert_equal 0, zero.fetch(:argument)
      assert_equal 0, zero.dig(:assignments, 0, :source, :literal)
      assert_equal [4, 10], inputs.dig('rest.rb', :entry_pcs)
      assert_equal 1, inputs.dig('conditional.rb', :argument)
      assignments = inputs.dig('conditional.rb', :assignments)
      assert_equal(%w[initial update], assignments.map { |o| o.dig(:source, :subject) })
      assert inputs.dig('guarded.rb', :when_truthy)
      assert_nil inputs.dig('maybe.rb', :assignments, 0, :source).fetch(:literal)
      refute inputs.fetch('overwritten.rb').key?(:argument)
      assert_equal 2, inputs.dig('overwritten.rb', :assignments, 0, :source, :literal)

      OptionalInputs::HELD.each { |kind| File.write("#{kind}.rb", OptionalInputs.definition(kind, 1)) }
      git('commit', '-qam', 'force incompatible proposals')
      assert_includes cli(*verify, exit_code: 2), 'verification failed'
    end
  end

  def test_branch_and_loop_sources_are_checked_again_when_verifying_a_commit
    forms = ValuePaths::FORMS.keys.each_with_index.to_h { |form, i| [form, "path_#{i}.rb"] }
    sources = forms.to_h { |form, name| [name, ValuePaths.definition(form, 0)] }
    project(sources) do
      args = "#{NUMBER},number:n"
      opts = ['-j2', "--lean=#{SiteInventory::CHECKER}", "--assume=#{args}"]
      cli(*opts, "--only=#{COP}", '--commit=all')
      forms.each do |form, name|
        side = ValuePaths::FORMS.fetch(form) ? 1 : 0
        assert_equal ValuePaths.definition(form, side), File.read(name), form
      end
      verify = [*opts, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify).first.fetch(:event)
      files = SiteInventory.new(Dir.pwd, args).run(require_entries: true).fetch(:files)
      assert_equal 39, files.size
      check_path_inputs(forms, files)

      forms.each do |form, name|
        File.write(name, ValuePaths.definition(form, 1)) unless ValuePaths::FORMS.fetch(form)
      end
      git('commit', '-qam', 'force incompatible paths')
      assert_includes cli(*verify, exit_code: 2), 'verification failed'
    end
  end

  def test_unobserved_forward_jumps_across_methods_handlers_and_optional_entries
    law = ForwardJumps::LAW
    args = "#{law},#{NUMBER},number:n"
    sources = ForwardJumps::FORMS.keys.to_h { |kind| ["#{kind}.rb", ForwardJumps.definition(kind, 0)] }
    sources['mixed.rb'] = "#{sources.fetch('local.rb')}\ndef measure(n)\n  n > 0\nend\n"
    sources['condition.rb'] = sources.fetch('local.rb').sub('flag', 'n').sub('if flag', 'if n > 0')
    sources['shared.rb'] = sources.fetch('call.rb').sub('flag, x', 'flag, n').gsub('finish', 'n > 0')
    sources['capture.rb'] = <<~RUBY
      def self.pick(flag)
        if flag
          value = 1
        else
          value = 2
        end
        Ractor.make_shareable(-> { value }).call
      end
    RUBY
    config = "#{CONFIG}\nStyle/IdenticalConditionalBranches:\n  Enabled: true\n"
    project(sources, config: config) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Style/ConditionalAssignment,Style/IdenticalConditionalBranches,Style/NumericPredicate']
      assert_empty cli(*fix, '--diff')
      cli(*fix, "--assume=#{args}", '--commit=all')
      ForwardJumps::FORMS.each_key do |kind|
        assert_equal ForwardJumps.definition(kind, 1), File.read("#{kind}.rb")
      end
      assert_equal "#{ForwardJumps.definition(:local, 1)}\ndef measure(n)\n  n.positive?\nend\n", File.read('mixed.rb')
      assert_equal ForwardJumps.definition(:local, 1).sub('flag', 'n').sub('if flag', 'if n.positive?'),
                   File.read('condition.rb')
      assert_equal ForwardJumps.definition(:call, 1).sub('flag, x', 'flag, n').sub('finish', 'n.positive?'),
                   File.read('shared.rb')
      assert_equal sources.fetch('capture.rb'), File.read('capture.rb')
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{args}").first.fetch(:event)
      [law, "#{NUMBER},number:n"].each do |part|
        assert_includes cli(*verify, "--assume=#{part}", exit_code: 2), 'verification failed'
      end
      files = SiteInventory.new(Dir.pwd, args).run(require_entries: true).fetch(:files)
      assert_equal sources.keys.sort - ['capture.rb'], files.keys.sort
      files.each_value do |row|
        assert_equal 'Site.Exec.Jumps.binary', row.fetch(:conditional)
        assert_equal 'Site.Exec.Jumps.file', row.dig(:file_entry, :theorem)
        assert_includes row.fetch(:observes), 'retained-poll-inputs'
        refute_includes row.fetch(:observes), 'poll-inputs'
      end
      assert_equal 'prism_combined', files.dig('mixed.rb', :matched_by)
      rules = files.fetch('mixed.rb').fetch(:bodies).flat_map { |body| body.fetch(:rules) }
      assert_equal [NUMBER, law], rules.sort
      { 'condition.rb' => 1, 'shared.rb' => 2 }.each do |name, count|
        body = files.fetch(name).fetch(:bodies).fetch(0)
        assert_equal 'prism_combined', files.dig(name, :matched_by)
        assert_equal [*Array.new(count, NUMBER), law], body.fetch(:rules).sort
        assert_equal count, body.dig(:entry, :claims).size
        assert_equal [law], body.fetch(:on_each_visit).last.fetch(:requires)
      end
      assert_equal 2, files.dig('rescued.rb', :file_entry, :quiet_at_entry).size
      assert_equal 1, files.dig('rescued.rb', :file_entry, :inherited).size
      triple = files.fetch('triple.rb').fetch(:bodies).first
      assert_equal 2, triple.fetch(:entries).size
      assert_equal [law, law], triple.fetch(:rules)
      triple.fetch(:on_each_visit).each do |site|
        assert_equal [law], site.fetch(:requires)
        assert_equal 'poll', site.fetch(:omitted)
        assert_operator site.fetch(:target), :>, site.fetch(:after).first
      end
    end
  end

  def test_literal_interpolation_keeps_dynamic_calls_and_protects_mutability
    sources = Interpolation::FORMS.keys.to_h { |kind| ["#{kind}.rb", Interpolation.definition(kind, 0)] }
    project(sources, config: "#{CONFIG}\nLint/LiteralInInterpolation:\n  Enabled: true\n") do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Lint/LiteralInInterpolation']
      law = 'literal-interpolation'
      assert_empty cli(*fix, '--diff')
      cli(*fix, "--assume=#{law}", '--commit=all')
      Interpolation::FORMS.each_key do |kind|
        expected = Interpolation.definition(kind, Interpolation::HELD.include?(kind) ? 0 : 1)
        assert_equal expected, File.read("#{kind}.rb"), kind.to_s
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{law}").first.fetch(:event)
      assert_includes cli(*verify, exit_code: 2), 'verification failed'
      files = SiteInventory.new(Dir.pwd, law).run(require_entries: true).fetch(:files)
      assert_equal sources.keys.sort - Interpolation::HELD.map { |kind| "#{kind}.rb" }, files.keys.sort
      claims = files.transform_values do |file|
        file.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }.fetch(:entry).fetch(:claims)
      end
      assert_equal 2, claims.fetch('double.rb').size
      many = claims.fetch('many.rb').first
      assert_equal law, many.fetch(:contract)
      assert_equal 2, many.fetch(:retained).size
      assert_equal 2, many.fetch(:removed_conversions)
      assert_empty many.fetch(:entry_slots)
      assert_equal 0, claims.fetch('literal.rb').first.fetch(:after_parts)
    end
  end

  def test_array_offsets_keep_short_array_counterexamples_out_of_commits
    laws = ArrayOffsets::LAWS
    sources = ArrayOffsets::FORMS.keys.to_h { |kind| ["#{kind}.rb", ArrayOffsets.definition(kind, 0)] }
    project(sources, config: "#{CONFIG}\nStyle/NegativeArrayIndex:\n  Enabled: true\n") do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Style/NegativeArrayIndex']
      assert_empty cli(*fix, '--diff')
      all = "--assume=#{laws.join(',')}"
      cli(*fix, all, '--commit=all')
      ArrayOffsets::FORMS.each_key do |kind|
        expected = ArrayOffsets.definition(kind, ArrayOffsets::HELD.include?(kind) ? 0 : 1)
        assert_equal expected, File.read("#{kind}.rb")
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, all).first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      files = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal sources.keys.sort - ArrayOffsets::HELD.map { |kind| "#{kind}.rb" }, files.keys.sort
      claims = files.transform_values do |file|
        file.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }.fetch(:entry).fetch(:claims)
      end
      assert_equal 2, claims.fetch('two.rb').size
      assert_equal true, claims.fetch('implicit.rb').first.dig(:receiver, :self)
      assert_equal [1], claims.fetch('short.rb').first.fetch(:entry_slots)
      assert_equal [0], files.dig('short.rb', :bodies, 0, :entry, :inputs, :arguments)
      assert_equal ['items'], claims.fetch('method.rb').first.fetch(:pure)
      assert_equal ['@items'], claims.fetch('field.rb').first.fetch(:pure)
      assert_equal(-5, claims.fetch('negative.rb').first.fetch(:start))
      assert_equal false, claims.fetch('open_end.rb').first.fetch(:inclusive)
      assert_equal 3, claims.fetch('front.rb').first.fetch(:subtract)
    end
  end

  def test_indexed_reads_restore_the_stack_for_every_argument_and_entry
    laws = IndexedReads::LAWS
    sources = IndexedReads::FORMS.keys.to_h { |kind| ["#{kind}.rb", IndexedReads.definition(kind, 0)] }
    project(sources) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      cli(*flags, '--only=Style/SafeNavigation', "--assume=#{laws.join(',')}", '--commit=all')
      IndexedReads::FORMS.each_key do |kind|
        expected = IndexedReads.definition(kind, kind == :protected ? 0 : 1)
        assert_equal expected, File.read("#{kind}.rb")
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      files = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal sources.keys.sort - ['protected.rb'], files.keys.sort
      files.each_value { |file| assert_equal 'Site.Exec.Stack.Getters.binary', file.fetch(:getters) }
      nested = files.fetch('nested.rb').fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
      used = nested.fetch(:on_each_visit).flat_map { |point| point.fetch(:requires) }
      assert_equal %w[pure:fetch/2 pure:id pure:index/1 truthy:fetch/2], used.sort
    end
  end

  def test_short_circuit_paths_in_protected_bodies_and_optional_entries
    laws = BooleanPaths::LAWS
    files = BooleanPaths::FORMS.keys.to_h { |kind| ["#{kind}.rb", BooleanPaths.definition(kind, 0)] }
    config = "#{CONFIG}Style/IfWithBooleanLiteralBranches:\n  Enabled: true\n"
    project(files, config: config) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Style/IfWithBooleanLiteralBranches']
      assert_empty cli(*fix, '--diff')
      cli(*fix, "--assume=#{laws.join(',')}", '--commit=all')
      BooleanPaths::FORMS.each_key do |kind|
        assert_equal BooleanPaths.definition(kind, 1), File.read("#{kind}.rb"), kind.to_s
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      checked = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal files.keys.sort, checked.keys.sort
      checked.each { |name, file| check_conditional_paths(name, file) }
    end
  end

  def test_optional_dispatch_keeps_the_shared_poll_even_under_rescue
    laws = NilDispatch::LAWS
    files = NilDispatch::FORMS.keys.to_h { |kind| ["#{kind}.rb", NilDispatch.definition(kind, 0)] }
    config = "#{CONFIG}\nLint/RedundantSafeNavigation:\n  Enabled: true\n"
    project(files, config: config) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Lint/RedundantSafeNavigation']
      arg = "--assume=#{laws.join(',')}"
      poll = "--assume=#{laws.first}"
      assert_empty cli(*fix, poll, '--diff')
      cli(*fix, arg, '--commit=all')
      NilDispatch::FORMS.each_key do |kind|
        assert_equal NilDispatch.definition(kind, 1), File.read("#{kind}.rb")
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, arg).first.fetch(:event)
      assert_includes cli(*verify, poll, exit_code: 2), 'verification failed'
      entries = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal files.keys.sort, entries.keys.sort
      entries.each_value { |file| check_nil_dispatch(file) }
    end
  end

  def test_guarded_dispatch_proves_both_intermediate_changes_and_their_endpoints
    kinds = %i[local_direct cache_direct]
    files = kinds.to_h { |kind| ["#{kind}.rb", GuardedDispatch.definition(kind, 0)] }
    config = "#{CONFIG}\nLint/RedundantSafeNavigation:\n  Enabled: true\nStyle/SafeNavigation:\n  Enabled: true\n"
    project(files, config: config) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Lint/RedundantSafeNavigation,Style/SafeNavigation']
      laws = GuardedDispatch::LAWS
      arg = "--assume=#{laws.join(',')}"
      base = git('rev-parse', 'HEAD').strip
      cli(*fix, arg, '--commit=cop')
      assert_equal 2, cli(*flags, arg, '--verify=cop', base).size
      assert_equal 'verified', cli(*flags, arg, '--verify=all', base).first.fetch(:event)
      kinds.each do |kind|
        mid = kind.to_s.sub('_direct', '_safe').to_sym
        assert_equal GuardedDispatch.definition(mid, 1).chomp, git('show', "HEAD^:#{kind}.rb")
        assert_equal GuardedDispatch.definition(kind, 1), File.read("#{kind}.rb")
      end

      git('switch', '-qc', 'together', base)
      cli(*fix, arg, '--commit=all')
      assert_empty git('diff', 'main', 'together')
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, arg).first.fetch(:event)
      laws.drop(1).each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      entries = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal files.keys.sort, entries.keys.sort
      entries.each { |name, file| check_guarded_dispatch(name, file) }
    end
  end

  def test_stable_reads_preserve_each_exit_through_rescue_and_retry
    files = SuspendedReads::FORMS.to_h { |kind, _| ["#{kind}.rb", SuspendedReads.definition(kind, 0)] }
    project(files) do
      verify = ['-j2', "--lean=#{SiteInventory::CHECKER}", '--verify=all', 'HEAD^..HEAD']
      laws = SuspendedReads::LAWS
      SuspendedReads::FORMS.each_key { |kind| File.write("#{kind}.rb", SuspendedReads.definition(kind, 1)) }
      git('commit', '-qam', 'move the stable operand before the condition')
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.reject { |law| law == 'unobserved-branch-polls' }.each do |omit|
        assert_includes cli(*verify, "--assume=#{(laws - [omit]).join(',')}", exit_code: 2), 'verification failed'
      end
      results = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal files.keys.sort, results.keys.sort
      results.each do |path, file|
        body = file.fetch(:bodies).find { |part| part.fetch(:label) == 'probe' }
        assert body.fetch(:handlers)
        claim = body.dig(:entry, :claims).find { |row| row[:contract] == 'stable-read' }
        assert_equal 'after', claim.fetch(:early)
        name = path == 'local.rb' ? 'local:base' : SuspendedReads::FORMS.fetch(File.basename(path, '.rb').to_sym)
        assert_equal ['unobserved-branch-polls', "stable-read:#{name}"], claim.fetch(:requires)
        branches = path == 'chain.rb' ? 2 : 1
        assert_equal branches, claim.fetch(:tests).size
        assert_equal branches + 1, claim.fetch(:exits).size
      end
    end
  end

  def test_commit_and_verify_conditional_assignments_with_and_without_a_local_producer
    files = { 'slot.rb' => "if foo\n  bar += 1\nelse\n  bar += 2\nend\n",
              'field.rb' => "@sum = 1\nif ready?\n  @sum += 1\nelse\n  @sum += 2\nend\n" }
    project(files) do
      common = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      laws = %w[unobserved-branch-polls unobserved-forward-jumps closed-captures
                stable-read:local:bar stable-read:@sum]
      opts = [*common, "--assume=#{laws.join(',')}"]
      assert_equal 1, cli(*opts, '--commit=all', '--only', 'Style/ConditionalAssignment').last.fetch(:commits)
      assert_includes File.read('slot.rb'), 'bar += if foo'
      assert_includes File.read('field.rb'), '@sum += if ready?'
      assert_equal 'verified', cli(*opts, '--verify=all', 'HEAD^..HEAD').first.fetch(:event)
      inventory = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true)
      claim = inventory.dig(:files, 'slot.rb', :bodies, 0, :entry, :claims, 0)
      assert_equal 'present', claim.dig(:input, :property)
      assert_equal [0], claim.fetch(:entry_slots)
      assert_includes cli(*common, "--assume=#{laws.take(3).join(',')}", '--verify=all', 'HEAD^..HEAD',
                          exit_code: 2), 'verification failed'
    end
  end

  def test_an_exact_nil_check_covers_all_four_receiver_classes_under_rescue
    sources = NilPredicates::FORMS.to_h { |kind, _| ["#{kind}.rb", NilPredicates.definition(kind, 0)] }
    project(sources) do
      verify = ['-j2', "--lean=#{SiteInventory::CHECKER}", '--verify=all', 'HEAD^..HEAD']
      laws = NilPredicates::LAWS
      NilPredicates::FORMS.each_key do |kind|
        File.write("#{kind}.rb", NilPredicates.definition(kind, 1))
      end
      git('commit', '-qam', 'use optional sends in nil tests')
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        result = cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2)
        assert_includes result, 'verification failed', law
      end
      files = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal sources.keys.sort, files.keys.sort
      files.each do |name, file|
        body = file.fetch(:bodies).find { |part| part.fetch(:label) == 'probe' }
        assert body.fetch(:handlers)
        claim = body.dig(:entry, :claims).find { |row| row[:contract] == 'conditional-paths' }
        expected = %w[nil-comparison unobserved-branch-polls]
        expected.unshift('boolean-negation') if %w[chain.rb negate.rb].include?(name)
        assert_equal expected, claim.fetch(:requires).sort
        assert_nil claim.fetch(:input)
        absent, *live = claim.fetch(:cases)
        assert_equal 'nil', absent.fetch(:input)
        assert_nil absent.fetch(:replay)
        assert_equal(['false', 'true', 'other truthy value'], live.map { |path| path.fetch(:input) })
        assert_equal(['before'], live.map { |path| path.dig(:replay, :side) }.uniq)
      end
    end
  end

  def test_assignment_evidence_distinguishes_a_template_from_a_preserved_property
    init = { 'template.rb' => 'a, b, x = 1, 2, nil',
             'block.rb' => 'a, b, x = [], [], nil; items.each { |item| x = item if item }' }
    sources = init.transform_values { |setup| "def f; #{setup}; x.run if x; end\n" }
    project(sources) do
      laws = 'unobserved-branch-polls,non-false:local:x'
      init.each { |name, setup| File.write(name, "def f; #{setup}; x&.run; end\n") }
      git('commit', '-qam', 'use optional sends')
      verify = ['-j2', "--lean=#{SiteInventory::CHECKER}", "--assume=#{laws}", '--verify=all']
      assert_equal 'verified', cli(*verify, 'HEAD^..HEAD').first.fetch(:event)
      files = SiteInventory.new(Dir.pwd, laws).run(require_entries: true).fetch(:files)
      inputs = files.transform_values { |file| file.dig(:bodies, 0, :entry, :claims, 0, :input) }
      source = inputs.dig('template.rb', :assignments, 0, :source)
      assert_equal %w[putobject expandarray], source.values_at(:load, :operation)
      assert_equal [3, 2], source.values_at(:width, :stack_index)
      assert_equal 'Site.Exec.Stack.Unpack.packed_value', source.fetch(:theorem)
      assert_nil source.fetch(:literal)
      flow = inputs.fetch('block.rb')
      assert_equal 'Site.Exec.Stack.Lineage.resolved', flow.fetch(:theorem)
      assert_equal([flow.fetch(:slot)], flow.fetch(:preserved_properties).map { |row| row.fetch(:slot) })
      assert_nil flow.dig(:assignments, 0, :source).fetch(:literal)
      git('switch', '-qc', 'contradiction', 'HEAD^')
      File.write('template.rb', sources['template.rb'].sub('nil', 'false'))
      git('commit', '-qam', 'store false')
      File.write('template.rb', File.read('template.rb').sub('x.run if x', 'x&.run'))
      git('commit', '-qam', 'change guard on false')
      assert_includes cli(*verify, 'HEAD^..HEAD', exit_code: 2), 'verification failed'
    end
  end

  def test_closed_captures_supply_frame_evidence_for_commit_and_verify
    kinds = %i[direct other capture nested]
    files = kinds.to_h { |kind| ["#{kind}.rb", LocalStates.definition(kind, 0)] }
    project(files) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Style/ConditionalAssignment']
      arg = "--assume=#{LocalStates::FORWARD.join(',')}"
      poll = "--assume=#{LocalStates::FORWARD.first}"
      assert_empty cli(*fix, poll, '--diff')
      cli(*fix, arg, '--commit=all')
      kinds.each do |kind|
        side = %i[direct other].include?(kind) ? 1 : 0
        assert_equal LocalStates.definition(kind, side), File.read("#{kind}.rb")
      end
      %w[cop all].each do |mode|
        verify = [*flags, "--verify=#{mode}", 'HEAD^..HEAD']
        assert_equal 'verified', cli(*verify, arg).first.fetch(:event)
        assert_includes cli(*verify, poll, exit_code: 2), 'verification failed'
      end
      entries = SiteInventory.new(Dir.pwd, LocalStates::FORWARD.join(',')).run(require_entries: true).fetch(:files)
      assert_equal %w[direct.rb other.rb], entries.keys.sort
      entries.each_value { |file| check_closed_captures(file) }
    end
  end

  def test_shared_tail_and_moved_assignment_verify_per_cop_and_as_one_change
    laws = SharedTail::LAWS
    files = SharedTail::FORMS.keys.to_h { |kind| ["#{kind}.rb", SharedTail.definition(kind, 0)] }
    config = "#{CONFIG}\nStyle/IdenticalConditionalBranches:\n  Enabled: true\n"
    project(files, config: config) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Style/ConditionalAssignment,Style/IdenticalConditionalBranches']
      assert_empty cli(*fix, '--diff')
      args = "--assume=#{laws.join(',')}"
      base = git('rev-parse', 'HEAD').strip
      cli(*fix, args, '--commit=cop')
      assert_equal 2, cli(*flags, args, '--verify=cop', base).size
      assert_equal 'verified', cli(*flags, args, '--verify=all', base).first.fetch(:event)
      first = cli(*flags, "--assume=#{laws.last}", '--verify=all', "#{base}..HEAD^")
      assert_equal 'verified', first.first.fetch(:event)
      git('switch', '-qc', 'together', base)
      cli(*fix, args, '--commit=all')
      SharedTail::FORMS.each_key do |kind|
        assert_equal SharedTail.definition(kind, 1), File.read("#{kind}.rb")
      end
      assert_empty git('diff', 'main', 'together')
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, args).first.fetch(:event)
      laws.each { |law| assert_includes cli(*verify, "--assume=#{law}", exit_code: 2), 'verification failed' }
      entries = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal files.keys.sort, entries.keys.sort
      entries.each { |name, file| check_shared_tail(name, file) }
    end
  end

  def test_nil_guards_use_the_boolean_result_only_on_the_invoked_path
    laws = NilChoices::LAWS
    files = NilChoices::FORMS.keys.to_h { |kind| ["#{kind}.rb", NilChoices.definition(kind, 0)] }
    project(files) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Style/RedundantCondition']
      assert_empty cli(*fix, '--diff')
      cli(*fix, "--assume=#{laws.join(',')}", '--commit=all')
      NilChoices::FORMS.each_key do |kind|
        assert_equal NilChoices.definition(kind, 1), File.read("#{kind}.rb")
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each { |law| assert_includes cli(*verify, "--assume=#{law}", exit_code: 2), 'verification failed' }
      entries = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal files.keys.sort, entries.keys.sort
      entries.each { |name, file| check_nil_guards(name, file) }
    end
  end

  def test_boolean_materialization_checks_both_return_paths_and_their_interrupts
    laws = BooleanResults::LAWS
    files = BooleanResults::FORMS.keys.to_h { |kind| ["#{kind}.rb", BooleanResults.definition(kind, 0)] }
    config = "#{CONFIG}Style/IfWithBooleanLiteralBranches:\n  Enabled: true\n"
    project(files, config: config) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Style/IfWithBooleanLiteralBranches,Style/RedundantCondition']
      assert_empty cli(*fix, '--diff')
      cli(*fix, "--assume=#{laws.join(',')}", '--commit=all')
      BooleanResults::FORMS.each_key do |kind|
        assert_equal BooleanResults.definition(kind, 1), File.read("#{kind}.rb"), kind.to_s
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      checked = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal files.keys.sort, checked.keys.sort
      checked.each { |name, file| check_boolean_masks(name, file) }
    end
  end

  def test_two_way_choices_separate_unmatched_polls_from_synchronized_interrupts
    laws = BranchChoices::LAWS
    files = BranchChoices::FORMS.keys.to_h { |kind| ["#{kind}.rb", BranchChoices.definition(kind, 0)] }
    project(files) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Style/RedundantCondition']
      assert_empty cli(*fix, '--diff')
      cli(*fix, "--assume=#{laws.join(',')}", '--commit=all')
      BranchChoices::FORMS.each_key do |kind|
        assert_equal BranchChoices.definition(kind, 1), File.read("#{kind}.rb")
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      checked = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal files.keys.sort, checked.keys.sort
      checked.each { |name, file| check_choice_masks(name, file) }
    end
  end

  def test_a_false_repeat_assumption_can_admit_a_counterexample
    input = <<~RUBY
      def value
        @count = (@count || 0) + 1
      end

      p(value ? value : 0)
    RUBY
    project({ 'counter.rb' => input }) do
      flags = ["--lean=#{SiteInventory::CHECKER}", '--only=Style/RedundantCondition', '--diff']
      poll = 'unobserved-branch-polls'
      assert_empty cli(*flags)
      assert_empty cli(*flags, "--assume=#{poll},truthy:value")
      %w[pure:value unobserved-repeat:value].each do |wrong|
        assert_empty cli(*flags, "--assume=#{wrong}")
        assert_includes cli(*flags, "--assume=#{poll},#{wrong}"), '+p(value || 0)'
      end
    end
  end

  def test_branch_polls_are_scoped_to_the_proven_short_circuit
    laws = BranchPolls::LAWS
    files = BranchPolls::FORMS.keys.to_h { |kind| ["#{kind}.rb", BranchPolls.definition(kind, 0)] }
    project(files, config: "#{CONFIG}\nLint/UselessOr:\n  Enabled: true\n") do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Lint/UselessOr']
      assert_empty cli(*fix, '--diff')
      cli(*fix, "--assume=#{laws.join(',')}", '--commit=all')
      BranchPolls::FORMS.each_key do |kind|
        assert_equal BranchPolls.definition(kind, 1), File.read("#{kind}.rb")
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{law}", exit_code: 2), 'verification failed'
      end
      checked = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal files.keys.sort, checked.keys.sort
      checked.each do |name, file|
        check_branch_masks(name, file)
      end
    end
  end

  def test_branch_polls_share_a_file_with_forward_jumps_and_unprojected_methods
    args = [*BranchPolls::LAWS, ForwardJumps::LAW, NUMBER, 'number:n']
    text = lambda do |side|
      probe = BranchPolls.definition(:simple, side)
      tail = ForwardJumps.definition(:local, side)
      "#{probe}\n#{tail}\ndef measure(n)\n  #{side.zero? ? 'n > 0' : 'n.positive?'}\nend\n"
    end
    project({ 'mixed.rb' => text.call(0) }, config: "#{CONFIG}\nLint/UselessOr:\n  Enabled: true\n") do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      fix = [*flags, '--only=Style/ConditionalAssignment,Lint/UselessOr,Style/NumericPredicate']
      cli(*fix, "--assume=#{args.join(',')}", '--commit=all')
      assert_equal text.call(1), File.read('mixed.rb')
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{args.join(',')}").first.fetch(:event)
      [BranchPolls::LAWS, [ForwardJumps::LAW], [NUMBER, 'number:n']].each do |omit|
        assert_includes cli(*verify, "--assume=#{(args - omit).join(',')}", exit_code: 2), 'verification failed'
      end
      file = SiteInventory.new(Dir.pwd, args.join(',')).run(require_entries: true).dig(:files, 'mixed.rb')
      assert_equal 'Site.Exec.Elision.file', file.dig(:file_entry, :theorem)
      polls = file.fetch(:bodies).flat_map { |b| b.fetch(:on_each_visit) }.select { |p| p[:omitted] == 'poll' }
      assert_equal [%w[after jump], %w[before branchif]], polls.map { |p| p.values_at(:side, :opcode) }.sort
    end
  end

  def test_redirected_nil_exits_compose_during_selection_and_across_the_whole_commit
    laws = RedirectedTests::LAWS
    files = RedirectedTests::FORMS.keys.to_h { |kind| ["#{kind}.rb", RedirectedTests.definition(kind, 0)] }
    project(files) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      cli(*flags, '--only=Lint/SafeNavigationChain', "--assume=#{laws.join(',')}", '--commit=all')
      RedirectedTests::FORMS.each_key do |kind|
        assert_equal RedirectedTests.definition(kind, 1), File.read("#{kind}.rb")
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      checked = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal files.keys.sort, checked.keys.sort
      checked.each_value { |file| assert file.fetch(:file_entry) }
      body = checked.fetch('earlier.rb').fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
      assert body.fetch(:handlers)
      used = body.fetch(:on_each_visit).flat_map { |point| point.fetch(:requires) }
      assert_equal %w[non-nil:middle non-nil:pick non-nil:source], used.sort
    end
  end

  def test_qualified_returns_cover_arguments_and_repeated_literal_blocks
    laws = RetainedCall::LAWS
    config = "#{CONFIG}\nStyle/SafeNavigation:\n  MaxChainLength: 8\n  ConvertCodeThatCanStartToReturnNil: true\n"
    sources = RetainedCall::FORMS.keys.to_h { |kind| ["#{kind}.rb", RetainedCall.definition(kind, 0)] }
    project(sources, config: config) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      cli(*flags, '--only=Style/SafeNavigation', "--assume=#{laws.join(',')}", '--commit=all')
      RetainedCall::FORMS.each_key do |kind|
        expected = RetainedCall.definition(kind, kind == :escape ? 0 : 1)
        assert_equal expected, File.read("#{kind}.rb")
      end
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      files = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal sources.keys.sort - ['escape.rb'], files.keys.sort
      both = files.fetch('both.rb')
      assert_equal 'Site.Exec.Stack.Getters.binary', both.fetch(:getters)
      body = both.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
      assert body.fetch(:handlers)
      used = body.fetch(:on_each_visit).flat_map { |point| point.fetch(:requires) }
      assert_equal %w[non-false:source non-nil:one/2/block pure:source], used.sort
    end
  end

  def test_successive_reads_keep_the_original_handler_and_each_postcondition
    config = "#{CONFIG}\nStyle/SafeNavigation:\n  MaxChainLength: 8\n  ConvertCodeThatCanStartToReturnNil: true\n"
    before = ReadChain.definition(:repeat, 0)
    after = ReadChain.definition(:repeat, 1)
    laws = %w[pure:source non-false:source pure:child non-false:child pure:item non-false:item]
    partial = ReadChain.definition(:first, 0)
    project({ 'chain.rb' => before, 'partial.rb' => partial }, config: config) do
      flags = ['-j2', "--lean=#{SiteInventory::CHECKER}"]
      only = ['--only=Style/SafeNavigation', "--assume=#{laws.join(',')}"]
      serial = cli('--diff', '-j1', flags.last, *only)
      assert_equal serial, cli('--diff', *flags, *only)
      assert_equal before, File.read('chain.rb')
      rows = cli(*flags, *only, '--commit=all')
      assert_equal 3, rows.find { |row| row[:path] == 'chain.rb' }.fetch(:attempts)
      assert_equal after, File.read('chain.rb')
      assert_equal partial, File.read('partial.rb')
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      file = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files).fetch('chain.rb')
      assert_equal 'Site.Exec.Stack.Getters.binary', file.fetch(:getters)
      body = file.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
      assert body.fetch(:handlers)
      assert_equal laws.sort, body.dig(:on_each_visit, 0, :requires).sort
      claim = body.dig(:entry, :claims, 0)
      assert_equal 'non-false:item', claim.fetch(:postcondition)
      points = claim.fetch(:checkpoints)
      assert_equal(%w[non-false:source non-false:child], points.map { |g| g.fetch(:postcondition) })
      assert(points.all? { |g| g[:reload] && g[:branch] == 'branchunless' })
    end
  end

  def test_getters_can_perform_predicates_and_replay_a_conditional_receiver
    source = "def probe\n  source.run if !source.nil?\nend\n"
    project({ 'probe.rb' => source }) do
      laws = %w[nil-comparison boolean-negation pure:source non-nil:source]
      flags = ['-j1', "--lean=#{SiteInventory::CHECKER}"]
      cli(*flags, '--only=Style/SafeNavigation', '--commit=all', "--assume=#{laws.join(',')}")
      assert_equal source.sub('source.run if !source.nil?', 'source&.run'), File.read('probe.rb')
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      result = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true)
      assert_equal 'Site.Exec.Stack.Getters.binary', result.dig(:files, 'probe.rb', :getters)
      collision = SiteInventory.new(Dir.pwd, (laws + %w[pure:nil?]).join(',')).run(require_entries: true)
      assert_nil collision.fetch(:files).fetch('probe.rb').fetch(:getters)
    end
  end

  def test_filter_before_conditional_repeat_respects_a_taken_interrupt_check_and_handlers
    laws = %w[nil-comparison boolean-negation non-nil:local:x]
    files = %i[negated reversed].to_h { |kind| ["#{kind}.rb", FilteredRead.definition(kind, 0)] }
    files['handled.rb'] = FilteredRead.definition(:negated, 0, handled: true)
    project(files) do
      flags = ['-j1', "--lean=#{SiteInventory::CHECKER}"]
      cli(*flags, '--only=Style/SafeNavigation', '--commit=all', "--assume=#{laws.join(',')}")
      assert_equal FilteredRead.definition(:negated, 1), File.read('negated.rb')
      assert_equal files['reversed.rb'], File.read('reversed.rb')
      assert_equal files['handled.rb'], File.read('handled.rb')
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      report = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).fetch(:files)
      assert_equal ['negated.rb'], report.keys
      probe = report.fetch('negated.rb').fetch(:bodies).find { |body| body[:label] == 'probe' }
      refute probe.fetch(:handlers)
      assert_equal laws.sort, probe.dig(:on_each_visit, 0, :requires).sort
      condition = probe.dig(:entry, :claims, 0)
      assert_equal 'non-nil:local:x', condition.fetch(:postcondition)
      assert_equal %w[nil? !], condition.fetch(:filters)
      assert_nil condition.fetch(:non_false)
      refute condition.fetch(:requires_truthy)
      assert_equal [0], condition.fetch(:entry_slots)
    end
  end

  def test_safe_navigation_proves_the_common_return_and_checks_the_entry
    before = <<~RUBY
      def example(x)
        x.run if x
      end

      def other
        if source
          source.run
        end
      end
    RUBY
    after = before.sub('x.run if x', 'x&.run').sub(/if source.*?end/m, 'source&.run')
    laws = %w[truthy:local:x pure:source truthy:source]
    weak = laws.map { |law| law.sub('truthy:', 'non-false:') }
    flags = ['-j1', "--lean=#{SiteInventory::CHECKER}"]
    project({ 'probe.rb' => before }) do
      only = '--only=Style/SafeNavigation'
      assert_empty cli('--diff', *flags, only, "--assume=#{weak.join(',')}")
      cli('--commit=all', *flags, only, "--assume=#{laws.join(',')}")
      assert_equal after, File.read('probe.rb')
      verify = [*flags, '--verify=all', 'HEAD^..HEAD']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      assert_includes cli(*verify, "--assume=#{weak.join(',')}", exit_code: 2), 'verification failed'
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'probe.rb')
      assert_equal 'Site.Exec.Stack.Context.Scheme.file', row.dig(:file_entry, :theorem)
      assert_nil row.fetch(:getters)
      bodies = row.fetch(:bodies).select { |body| %w[example other].include?(body[:label]) }
      assert_equal 2, bodies.size
      example = bodies.find { |body| body[:label] == 'example' }
      assert_equal [0], example.dig(:entry, :claims, 0, :entry_slots)
      bodies.each do |body|
        assert_equal 1, body.fetch(:terminal_pairs).size
        assert body.dig(:entry, :claims, 0, :requires_truthy)
      end
    end
  end

  def test_two_ivar_changes_can_shift_caches_of_other_instructions
    before = <<~RUBY
      def call
        @first.run if @first
        @second.run if @second
        @written = 1
        [defined?(@other), @written]
      end
    RUBY
    after = before.sub('@first.run if @first', '@first&.run').sub('@second.run if @second', '@second&.run')
    laws = %w[pure:@first truthy:@first pure:@second truthy:@second]
    project({ 'vars.rb' => before }) do
      flags = ['-j1', "--lean=#{SiteInventory::CHECKER}", "--assume=#{laws.join(',')}"]
      cli('--commit=all', *flags, '--only=Style/SafeNavigation')
      assert_equal after, File.read('vars.rb')
      assert_equal 'verified', cli('--verify=all', *flags, 'HEAD^..HEAD').first.fetch(:event)
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'vars.rb')
      assert_equal 'Site.Exec.Stack.Getters.binary', row.fetch(:getters)
      changes = row.fetch(:bodies).flat_map { |b| b.fetch(:on_each_visit) }
      assert_equal(%w[@first @second], changes.map { |c| c.fetch(:subject) })
      File.write('vars.rb', after.sub('defined?(@other)', 'defined?(@written)'))
      git('commit', '-qam', 'change the tested field')
      assert_includes cli('--verify=all', *flags, 'HEAD~2..HEAD', exit_code: 2), 'verification failed'
    end
  end

  def test_inspect_an_unobserved_repeat_with_a_concrete_cache_body
    before = <<~RUBY
      def fetch
        @cached ||= compute
      end

      def probe
        fetch && fetch.succ
      rescue Interrupt
        :interrupt
      ensure
        record
      end
    RUBY
    after = before.sub('fetch && fetch.', 'fetch&.')
    laws = %w[unobserved-repeat:fetch non-false:fetch]
    project({ 'cache.rb' => before }) do
      File.write('cache.rb', after)
      git('commit', '-qam', 'explicitly assume an unobserved repeat')
      flags = ['-j1', "--lean=#{SiteInventory::CHECKER}", '--verify=all', 'HEAD^..HEAD']
      assert_includes cli(*flags, '--assume=non-false:fetch', exit_code: 2), 'verification failed'
      assert_equal 'verified', cli(*flags, "--assume=#{laws.join(',')}").first.fetch(:event)
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'cache.rb')
      assert_equal 'Site.Exec.Stack.Getters.binary', row.fetch(:getters)
      claim = row.fetch(:bodies).find { |r| r[:label] == 'probe' }.dig(:entry, :claims, 0)
      assert_equal 'fetch', claim.fetch(:unobserved_repeat)
      assert_empty claim.fetch(:pure)
    end
  end

  def test_independent_reads_use_the_same_contract_for_multiple_entry_states
    text = <<~RUBY
      def query(x)
        source.data && source.data.perform(x)
      end
      def fallback
        FOO::BAR && FOO::BAR.perform
      end
    RUBY
    laws = %w[pure:source pure:data non-false:data pure:const:FOO::BAR non-false:const:FOO::BAR]
    project({ 'reads.rb' => text }) do
      File.write('reads.rb', text.gsub(/(source\.data|FOO::BAR) && \1\./, '\1&.'))
      git('commit', '-qam', 'two independent reads')
      row = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true).dig(:files, 'reads.rb')
      assert_equal 'Site.Exec.Stack.Getters.binary', row.fetch(:getters)
      assert_equal 'Site.Exec.Stack.Uniform.binary', row.fetch(:uniform)
      claims = row.fetch(:bodies).filter_map { |b| b.dig(:entry, :claims) }.flatten
      assert_equal 2, claims.size
      assert_empty(claims.flat_map { |c| c.fetch(:entry_slots) })
      assert_equal %w[source data], claims.find { |c| c[:non_false] == 'data' }.fetch(:pure)
    end
  end

  def test_literal_receivers_share_a_file_with_guards_and_handlers
    before = <<~RUBY
      def f(x)
        note(1.days.ago)
        "name"&.starts_with?(fetch(x), x.to_s)
      rescue Problem
        [x].prepend(recover)
      ensure
        record(x == nil)
      end
    RUBY
    after = before.sub('1.days', '1.day').sub('starts_with?', 'start_with?')
                  .sub('prepend', 'unshift').sub('x == nil', 'x.nil?')
    laws = %w[method-alias:Integer:day:days method-alias:String:starts_with?:start_with?
              method-alias:Array:prepend:unshift nil-comparison]
    project({ 'names.rb' => before }) do
      File.write('names.rb', after)
      git('commit', '-qam', 'mixed aliases')
      verify = ["--lean=#{SiteInventory::CHECKER}", '--verify=all', 'HEAD^..HEAD', '-j1']
      assert_equal 'verified', cli(*verify, "--assume=#{laws.join(',')}").first.fetch(:event)
      laws.each do |law|
        assert_includes cli(*verify, "--assume=#{(laws - [law]).join(',')}", exit_code: 2), 'verification failed'
      end
      result = SiteInventory.new(Dir.pwd, laws.join(',')).run(require_entries: true)
      row = result.fetch(:files).fetch('names.rb')
      assert_equal 'prism_combined', row.fetch(:matched_by)
      assert_equal 'Site.Exec.Stack.Uniform.binary', row.fetch(:uniform)
      parent = row.fetch(:bodies).find { |item| item.fetch(:label) == 'f' }
      calls = parent.dig(:entry, :claims).select { |c| c[:contract] == 'method-alias' }
      assert_equal %w[Array Integer String], calls.map { |c| c.fetch(:class) }.sort
      guarded = calls.find { |c| c[:guarded] }
      assert_equal %w[starts_with? start_with?], guarded.fetch(:names)
      assert_equal 2, guarded.fetch(:argc)
    end
  end

  def test_unchanged_owner_still_needs_the_edited_rescue
    source = <<~RUBY
      def get_label(name = get_string)
        Label::Str.new(name)
      rescue ArgumentError => e
        raise DecodeError.new(e.message)
      end
    RUBY
    project({ 'owner.rb' => source }) do
      cop = 'Style/RaiseArgs'
      batch = Queneau::Inspector.new([cop]).propose('owner.rb', source, cop)
      assert_equal source.sub('DecodeError.new(e.message)', 'DecodeError, e.message'), batch.text
      File.write('owner.rb', batch.text)
      git('commit', '-qam', 'change only a rescue')
      inventory = SiteInventory.new(Dir.pwd, 'exception-construction,exception:DecodeError')
      report = inventory.run(require_entries: true).fetch(:files).fetch('owner.rb')
      assert_equal 1, report.fetch(:bodies).length
      child = report.fetch(:bodies).first
      assert_equal 'rescue in get_label', child.fetch(:label)
      file = report.fetch(:file_entry)
      assert_equal 'Site.Exec.Stack.Context.Scheme.file', file.fetch(:theorem)
      assert_equal 3, file.fetch(:bodies)
      assert_equal 4, file.fetch(:entries)
      assert_equal 2, file.fetch(:with_conditions)
      parent = file.fetch(:inherited).fetch(0)
      assert_equal 'get_label', parent.fetch(:label)
      assert_equal 2, parent.fetch(:entries).size
      assert_includes parent.fetch(:scope), child.fetch(:index)
      assert_equal child.dig(:entry, :claims), parent.fetch(:claims)
    end
  end

  def test_lookup_survives_argument_evaluation
    project({ 'factory.rb' => FactoryFixtures::BEFORE }) do
      cop = 'Style/RaiseArgs'
      batch = Queneau::Inspector.new([cop]).propose('factory.rb', FactoryFixtures::BEFORE, cop)
      assert_equal 2, batch.pending
      assert_equal FactoryFixtures::AFTER, batch.text
      File.write('factory.rb', batch.text)
      git('commit', '-qam', 'exception construction')
      laws = 'exception-construction,exception:Problem'
      rows = SiteInventory.new(Dir.pwd, laws).run.fetch(:files).fetch('factory.rb').fetch(:bodies)
      assert_equal 1, rows.size
      row = rows.first
      assert_equal 'Site.Exec.Stack.Exceptions.binary', row.fetch(:exception_entry)
      assert_equal 'check', row.fetch(:label)
      sites = row.fetch(:on_each_visit)
      assert_equal([1, 0], sites.map { |site| site.fetch(:exception_source).fetch(:argc) })
      sites.each do |site|
        source = site.fetch(:exception_source)
        assert_equal 'Problem', source.fetch(:class)
        refute source.fetch(:builtin)
        assert_operator source.fetch(:lookup_pc), :<, site.fetch(:before).first
      end
      assert_raises(Queneau::Error) { SiteInventory.new(Dir.pwd, 'exception-construction').run }
    end
  end

  def test_track_assignments_and_truth_guards
    code = <<~RUBY
      def guarded(st)
        n = st.blksize
        return nil unless n
        n == 0
      end

      def stored(d)
        if (n = d[:seconds])
          n < 0
        end
      end

      def converted(d)
        n = d.to_i
        n > 0
      end

      def other(d, flag)
        n = d.to_i
        n > 0 if flag
      end
    RUBY
    project({ 'numbers.rb' => code }) do
      batch = Queneau::Inspector.new([COP]).propose('numbers.rb', code, COP)
      assert_equal 4, batch.pending
      File.write('numbers.rb', batch.text)
      git('commit', '-qam', 'number sources')
      files = SiteInventory.new(Dir.pwd, [NUMBER, 'number:n'].join(',')).run.fetch(:files)
      bodies = files.fetch('numbers.rb').fetch(:bodies)
      observed = bodies.to_h do |row|
        src = row.fetch(:on_each_visit).fetch(0).fetch(:numeric_source)
        assert_empty src.fetch(:must_raise)
        [row.fetch(:label), [src.fetch(:via), src.fetch(:stores).map { |store| store.fetch(:subject) }]]
      end
      assert_equal({ 'guarded' => ['guarded', ['blksize']], 'stored' => ['guarded', ['[]']],
                     'converted' => ['assigned', ['to_i']], 'other' => ['assigned', ['to_i']] }, observed)
    end
  end

  def test_return_contract_distinguishes_nil_from_false
    before = <<~RUBY
      def file?
        s = lstat!
        s && s.file?
      end

      def fail!
        raise ArgumentError.new
      end
    RUBY
    after = before.sub('s && s.', 's&.').sub('ArgumentError.new', 'ArgumentError')
    project({ 'call.rb' => before }) do
      File.write('call.rb', after)
      git('commit', '-qam', 'conditional access')
      report = SiteInventory.new(Dir.pwd, 'exception-construction,non-false:lstat!').run.fetch(:files)
      body = report.fetch('call.rb').fetch(:bodies).fetch(0)
      item = body.fetch(:entry).fetch(:claims).fetch(0)
      assert_equal 'returns', item.fetch(:contract)
      assert_equal 'non-false', item.fetch(:result)
      assert_equal 'lstat!', item.fetch(:input).fetch(:subject)
      assert_raises(Queneau::Error) { SiteInventory.new(Dir.pwd, 'exception-construction,non-nil:lstat!').run }
    end
  end

  def test_alias_receiver_with_entry_and_assignments
    text = <<~RUBY
      def read(rest)
        options = rest.shift unless rest.empty?
        options ||= {}
        options.has_key?(:encoding)
      end

      def rerun(options, retrying)
        options = options.dup if retrying
        options.has_key?(:encoding)
      end

      def other(options)
        options.fetch(:more).has_key?(:encoding)
      end
    RUBY
    project({ 'aliases.rb' => text }) do
      cop = 'Style/PreferredHashMethods'
      batch = Queneau::Inspector.new([cop]).propose('aliases.rb', text, cop)
      assert_equal 3, batch.pending
      File.write('aliases.rb', batch.text)
      git('commit', '-qam', 'key lookup')
      data = SiteInventory.new(Dir.pwd, 'hash-key-alias').run.fetch(:files)
      read, rerun, other = data.fetch('aliases.rb').fetch(:bodies)
      assert_equal 'fetch', other.dig(:entry, :claims, 0, :input, :subject)
      assert_equal({ binding: 'positional', contextual: false, slots: [0], nil_slots: [0], arguments: [] },
                   read.dig(:entry, :inputs))
      assert_equal [0], rerun.dig(:entry, :inputs, :arguments)
      receiver = read.fetch(:entry).fetch(:claims).first
      assert_equal 'hash-key-alias', receiver.fetch(:contract)
      assert_equal receiver.fetch(:pc) - 4, receiver.fetch(:receiver_pc)
      vars = receiver.fetch(:input)
      assert_equal [{ pc: 0, argument: nil, slot: 0, when: ['truthy'] }], vars.fetch(:inputs)
      empty, shift = vars.fetch(:assignments).sort_by { |item| item.dig(:source, :operation) }
      assert_equal 'shift', shift.dig(:source, :subject)
      assert_equal ['truthy'], shift.fetch(:when)
      assert_equal 'newhash', empty.dig(:source, :operation)
      assert_equal %w[nil false truthy], empty.fetch(:when)
      retry_vars = rerun.fetch(:entry).fetch(:claims).first.fetch(:input)
      assert_equal 0, retry_vars.fetch(:argument)
      refute retry_vars.fetch(:when_truthy)
      assert_equal 'dup', retry_vars.dig(:assignments, 0, :source, :subject)
    end
  end

  def test_prepared_receiver_uses_the_value_before_the_key_or_offset_but_dispatches_after_it
    files = PreparedReceiver::EXPRESSIONS.keys.to_h do |kind|
      ["#{kind}.rb", PreparedReceiver.definition(kind, 0)]
    end
    project(files) do
      flags = ['-j1', "--lean=#{SiteInventory::CHECKER}"]
      laws = 'hash-key-alias,endless-slice'
      cops = 'Style/PreferredHashMethods,Style/SlicingWithRange'
      cli(*flags, '--commit=all', '--only', cops, "--assume=#{laws}")
      PreparedReceiver::EXPRESSIONS.each_key do |kind|
        assert_equal PreparedReceiver.definition(kind, 1), File.read("#{kind}.rb")
      end
      assert_equal 'verified', cli(*flags, '--verify=all', 'HEAD^..HEAD', "--assume=#{laws}").first.fetch(:event)
      files = SiteInventory.new(Dir.pwd, laws).run(require_entries: true).fetch(:files)
      keys, dynamic, literal = %w[hash.rb dynamic.rb literal.rb].map do |path|
        files.fetch(path).fetch(:bodies).find { |body| body[:label] == 'probe' }.dig(:entry, :claims, 0)
      end
      assert_equal 0, keys.dig(:input, :argument)
      assert_equal %w[putself putself send putobject send send], keys.fetch(:argument_setup)
      assert_equal 0, dynamic.dig(:receiver, :argument)
      assert_equal 'first', dynamic.dig(:start, :subject)
      assert_equal keys.fetch(:argument_setup)[0...-1], dynamic.fetch(:argument_setup)
      assert_equal 'obtain', literal.dig(:receiver, :subject)
      assert_equal 1, literal.dig(:start, :frozen_range_start)
    end
  end

  def test_prepared_receiver_does_not_infer_a_straight_argument_path_across_a_jump
    text = "def probe(h, flag)\n  h.has_key?(flag ? :a : :b)\nend\n"
    project({ 'keys.rb' => text }) do
      File.write('keys.rb', text.sub('has_key?', 'key?'))
      git('commit', '-qam', 'conditional argument')
      report = SiteInventory.new(Dir.pwd, 'hash-key-alias').run.fetch(:files).fetch('keys.rb')
      assert_equal 'prism_hash_key_alias', report.fetch(:matched_by)
      assert_nil report.fetch(:bodies).first.fetch(:entry)
      assert_nil report.fetch(:file_entry)
    end
  end

  def test_a_normal_return_can_refine_a_slice_receiver
    source = <<~RUBY
      def accepted(src, other)
        path = split(src) rescue nil
        i = common(path, other)
        path[i..-1]
      end

      def bypass(src, other)
        path = split(src) rescue nil
        common(path, other) if src
        path[other..-1]
      end

      def overwritten(src, other)
        path = split(src) rescue nil
        i = common(path, other)
        path = split(other) rescue nil
        path[i..-1]
      end
    RUBY
    project({ 'paths.rb' => source }) do
      cop = 'Style/SlicingWithRange'
      batch = Queneau::Inspector.new([cop]).propose('paths.rb', source, cop)
      assert_equal 3, batch.pending
      File.write('paths.rb', batch.text)
      git('commit', '-qam', 'slices')
      inventory = SiteInventory.new(Dir.pwd, 'endless-slice')
      report = inventory.run.fetch(:files)
      assert_nil report.fetch('paths.rb').fetch(:file_entry)
      error = assert_raises(RuntimeError) { inventory.run(require_entries: true) }
      assert_includes error.message, 'paths.rb'
      accepted, bypass, overwritten = report.fetch('paths.rb').fetch(:bodies)
      refute bypass.fetch(:entry)
      refute overwritten.fetch(:entry)
      rule = accepted.fetch(:entry).fetch(:claims).first
      assert_equal 'endless-slice', rule.fetch(:contract)
      use = rule.fetch(:receiver).fetch(:on_return_from).first
      assert_equal 'common', use.fetch(:subject)
      assert_equal 1, use.fetch(:depth)
      assert_equal use.fetch(:pc), rule.dig(:start, :assignments, 0, :pc)
    end
  end

  def test_branch_destination_handler_and_effect_changes_are_held
    edited = FrameFixtures::AFTER
    controls = [edited.sub('if n.positive?', 'unless n.positive?'),
                edited.sub('mark(choice)', 'mark(choice); extra'),
                edited.sub('retry if', 'return if'),
                edited.sub('rescue', 'rescue TypeError'),
                edited.sub('recover(n.zero?)', 'recover(n.negative?)'),
                edited.sub('finish(n.positive?)', 'finish(!n.positive?)'),
                edited.sub('choice = n.negative?', 'choice = n.positive?')]
    options = Queneau::ComparisonOptions.new
    OptionParser.new { |parser| options.register(parser) }.parse(%w[--lean])
    Queneau::VerificationPool.open(1, lean: SiteInventory::CHECKER, assume: LAWS) do |pool|
      results = pool.map([edited, *controls]) do |candidate, worker|
        worker.verifier(FrameFixtures::BEFORE, 'frames.rb', **options.policy).compare(candidate)
      end
      assert_equal 'prism_numeric_predicates', results.first.matched_by
      controls.zip(results.drop(1)).each do |candidate, result|
        refute_equal edited, candidate
        assert result.reason, candidate
      end
    end
  end

  private

  def check_conditional_paths(name, file)
    assert_equal 'Site.Exec.Elision.file', file.dig(:file_entry, :theorem)
    body = file.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
    assert_equal 2, body.fetch(:entries).size
    assert body.fetch(:handlers)
    claims = body.dig(:entry, :claims)
    three = %w[and_group.rb or_group.rb all_three.rb last_or.rb].include?(name)
    assert_equal three ? 3 : 2, claims.size
    claims.each do |claim|
      assert_equal 'conditional-paths', claim.fetch(:contract)
      expected = case claim.fetch(:requires)
                 when [], ['boolean-negation'] then ['nil', 'false', 'true', 'other truthy value']
                 when ['non-nil:bar'] then ['false', 'true', 'other truthy value']
                 else %w[false true]
                 end
      rows = claim.fetch(:cases)
      assert_equal(expected, rows.map { |row| row.fetch(:input) })
      assert(rows.all? { |row| row.fetch(:before).any? })
    end
    assert_equal %w[after before], body.fetch(:on_each_visit).filter_map { |p| p[:side] if p[:omitted] }.uniq.sort
  end

  def check_nil_dispatch(file)
    body = file.fetch(:bodies).find { |row| row.fetch(:rules).include?('conditional-paths') }
    assert body.fetch(:handlers)
    omitted = body.fetch(:on_each_visit).select { |row| row[:omitted] == 'poll' }
    assert_equal(['branchnil'], omitted.map { |row| row.fetch(:opcode) })
    claim = body.dig(:entry, :claims).find { |row| row.fetch(:contract) == 'conditional-paths' }
    assert_equal [NilDispatch::LAWS.last], claim.fetch(:requires)
    only_nil = claim.fetch(:cases).select { |path| path[:joint] }
    assert_equal(['nil'], only_nil.map { |row| row.fetch(:input) })
    assert_equal 'Site.Exec.Decision.Joint.take', only_nil.first.dig(:joint, :theorem)
  end

  def check_guarded_dispatch(name, file)
    body = file.fetch(:bodies).find { |row| row.dig(:entry, :claims)&.any? { |c| c[:contract] == 'conditional-paths' } }
    assert body.fetch(:handlers)
    assert_empty(body.fetch(:on_each_visit).select { |row| row[:omitted] == 'poll' })
    claim = body.dig(:entry, :claims).find { |row| row[:contract] == 'conditional-paths' }
    local = name.start_with?('local')
    reads = local ? ['non-false:local:item'] : %w[non-false:source unobserved-repeat:source]
    assert_equal (NilDispatch::LAWS + reads).sort, claim.fetch(:requires).sort
    absent, *positive = claim.fetch(:cases)
    assert_equal 'nil', absent.fetch(:input)
    assert_nil absent.fetch(:replay)
    assert_equal 'Site.Exec.Decision.Joint.take', absent.dig(:joint, :theorem)
    assert_equal(['true', 'other truthy value'], positive.map { |row| row[:input] })
    positive.each do |path|
      assert_equal 'Site.Exec.Decision.restore_side', path.dig(:replay, :theorem)
      assert_equal 'before', path.dig(:replay, :side)
      assert_nil path.fetch(:joint)
    end
  end

  def check_closed_captures(file)
    assert_equal 'Site.Exec.Elision.file', file.dig(:file_entry, :theorem)
    checks = file.fetch(:bodies).flat_map { |body| body.fetch(:frame_conditions) }
    assert_equal 1, checks.size
    assert_equal 'Site.Exec.Reassignment.observed', checks.first.fetch(:theorem)
    assert_equal ['closed-captures'], checks.first.fetch(:requires)
    assert_equal [{ slot: 1, name: 'value', before: 2, after: 1, stores: [2, 1] }], checks.first.fetch(:locals)
  end

  def check_shared_tail(name, file)
    assert_equal 'Site.Exec.Elision.file', file.dig(:file_entry, :theorem)
    probe = file.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
    assert_equal 2, probe.fetch(:entries).size
    assert_equal name != 'tail.rb', probe.fetch(:handlers)
    assert_empty(probe.dig(:entry, :claims).flat_map { |c| c.fetch(:requires) })
    missed = probe.fetch(:on_each_visit).select { |p| p[:omitted] == 'poll' }
    branch, jumps = missed.partition { |p| p.fetch(:opcode) != 'jump' }
    assert_equal([%w[before branchunless], %w[after branchif]], branch.map { |p| p.values_at(:side, :opcode) })
    assert_equal ['unobserved-branch-polls'], branch.flat_map { |p| p.fetch(:requires) }.uniq
    expected = { 'tail.rb' => [], 'protected.rb' => %w[before], 'store.rb' => %w[before before after] }
    assert_equal(expected.fetch(name), jumps.map { |p| p.fetch(:side) })
    jumps.each { |p| assert_equal ['unobserved-forward-jumps'], p.fetch(:requires) }
  end

  def check_nil_guards(name, file)
    assert_equal 'Site.Exec.Elision.file', file.dig(:file_entry, :theorem)
    body = file.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
    assert_equal 2, body.fetch(:entries).size
    assert_equal name != 'tail.rb', body.fetch(:handlers)
    guards = name == 'nested.rb' ? 2 : 1
    claims = body.dig(:entry, :claims)
    assert_equal(Array.new(guards, 'conditional-paths') << 'exact-boolean', claims.map { |c| c.fetch(:contract) })
    assert_equal(['boolean:ready?/1'], claims.flat_map { |c| c.fetch(:requires) })
    check_nil_path_inputs(claims.take(guards))
    check_guard_polls(name, body, guards)
  end

  def check_nil_path_inputs(claims)
    claims.each do |claim|
      rows = claim.fetch(:cases)
      assert_equal(['nil', 'false', 'true', 'other truthy value'], rows.map { |row| row.fetch(:input) })
      assert_operator rows[0].fetch(:after).size, :>, rows[1].fetch(:after).size
    end
  end

  def check_guard_polls(name, body, guards)
    quiet = body.fetch(:on_each_visit).select { |p| p[:omitted] == 'poll' }
    assert_equal(['unobserved-branch-polls'], quiet.flat_map { |p| p.fetch(:requires) }.uniq)
    expected = { 'branchnil' => guards * 2, 'branchunless' => 1 }
    expected['branchif'] = 1 if name == 'tail.rb'
    assert_equal(expected, quiet.map { |p| p.fetch(:opcode) }.tally)
    assert_equal name == 'tail.rb' ? 0 : 1, body.fetch(:paired_polls).size
  end

  def check_boolean_masks(name, file)
    assert_equal 'Site.Exec.Elision.file', file.dig(:file_entry, :theorem)
    body = file.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
    assert_equal 2, body.fetch(:entries).size
    assert_equal name != 'tail.rb', body.fetch(:handlers)
    claims = body.dig(:entry, :claims)
    count = name == 'twice.rb' ? 2 : 1
    assert_equal count, claims.size
    contract = name == 'keep.rb' ? 'exact-boolean' : 'conditional-paths'
    assert_equal [contract], claims.map { |claim| claim.fetch(:contract) }.uniq
    checked = claims.flat_map { |claim| claim.fetch(:requires) }
    expected = case name
               when 'inverse.rb' then %w[boolean-negation]
               when 'twice.rb' then %w[boolean-negation boolean:source?]
               else %w[boolean:source?]
               end
    assert_equal expected, checked.sort
    check_boolean_polls(name, body, count)
  end

  def check_boolean_polls(name, body, count)
    quiet = body.fetch(:on_each_visit).select { |p| p[:omitted] == 'poll' }
    jumps = %w[keep.rb tail.rb].include?(name) ? 0 : count
    expected = (['unobserved-branch-polls'] * count) + (['unobserved-forward-jumps'] * jumps)
    assert_equal expected.sort, quiet.flat_map { |p| p.fetch(:requires) }.sort
    assert_equal ['before'], quiet.map { |p| p.fetch(:side) }.uniq
    assert_equal name == 'keep.rb' ? 1 : 0, body.fetch(:paired_polls).size
  end

  def check_choice_masks(name, file)
    assert_equal 'Site.Exec.Elision.binary', file.fetch(:conditional)
    assert_equal 'Site.Exec.Elision.file', file.dig(:file_entry, :theorem)
    body = file.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
    assert_equal 2, body.fetch(:entries).size
    assert_equal name != 'tail.rb', body.fetch(:handlers)
    count = name == 'twice.rb' ? 2 : 1
    claims = body.dig(:entry, :claims)
    assert_equal count, claims.size
    claims.each do |claim|
      assert_equal 'replay-on-truthy-arm', claim.fetch(:contract)
      assert_nil claim.fetch(:postcondition)
      assert_equal name == 'direct.rb', claim.fetch(:direct)
    end
    paired = body.fetch(:paired_polls)
    assert_equal name == 'tail.rb' ? 0 : count, paired.size
    quiet = file.dig(:file_entry, :quiet_at_entry).first
    assert_equal count, quiet.fetch(:before).size
    assert_equal name == 'tail.rb' ? 1 : 0, quiet.fetch(:after).size
    paired.each do |pair|
      assert_equal 'Site.Exec.Elision.togetherPoll', pair.fetch(:theorem)
      %i[before after].each { |side| refute_includes quiet.fetch(side).map(&:last), pair.fetch(side) }
    end
  end

  def check_branch_masks(name, file)
    assert_equal 'Site.Exec.Elision.binary', file.fetch(:conditional)
    assert_equal 'Site.Exec.Elision.Matched.onlyPoll', file.fetch(:poll_projection)
    assert_equal 'Site.Exec.Elision.file', file.dig(:file_entry, :theorem)
    body = file.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }
    assert body.fetch(:handlers)
    assert_equal 2, body.fetch(:entries).size
    polls = body.fetch(:on_each_visit).select { |p| p[:omitted] == 'poll' }
    assert_equal name == 'twice.rb' ? 2 : 1, polls.size
    polls.each do |poll|
      assert_equal 'branchif', poll.fetch(:opcode)
      assert_equal 'before', poll.fetch(:side)
      assert_equal ['unobserved-branch-polls'], poll.fetch(:requires)
      assert_operator poll.fetch(:target), :>, poll.fetch(:before).first
    end
    masks = file.dig(:file_entry, :quiet_at_entry)
    locations = masks.flat_map { |m| m.fetch(:before) }.map(&:last).uniq.sort
    assert_equal polls.map { |p| p.fetch(:before).first }.sort, locations
    assert_empty(masks.flat_map { |m| m.fetch(:after) })
  end

  def check_path_inputs(forms, files)
    inputs = files.transform_values do |row|
      row.fetch(:bodies).find { |b| b.fetch(:label) == 'probe' }.fetch(:entry).fetch(:claims).first.fetch(:input)
    end
    conditional = inputs.fetch(forms.fetch('n = c && 2'))
    assert_equal 'Site.Exec.Stack.Lineage.resolved', conditional.fetch(:theorem)
    assert_equal([%w[nil false]], conditional.fetch(:inputs).map { |i| i.fetch(:when) })
    assert_equal 0, conditional.dig(:inputs, 0, :argument)
    assert_equal [[3, 0]], conditional.fetch(:preserved_stack_at_polls)
    fallback = inputs.fetch(forms.fetch('n = nil; n ||= 1'))
    assert_equal ['truthy'], fallback.fetch(:assignments).find { |e| e.dig(:source, :literal).nil? }.fetch(:when)
    paths = inputs.fetch(forms.fetch('n = c ? produce : other'))
    assert_equal %w[other produce], paths.fetch(:assignments).map { |e| e.dig(:source, :subject) }.sort
    looped = inputs.fetch(forms.fetch('n = c ? 1 : 2; while c; n = (x ? 3 : n); c = false; end'))
    assert_equal [1, 2, 3], looped.fetch(:assignments).map { |e| e.dig(:source, :literal) }.sort
  end

  def check_ipaddr(bodies)
    assert_equal(%w[unspecified? set mask!], bodies.map { |body| body.fetch(:label) })
    assert_nil bodies.first.fetch(:integer_entry)
    assert_equal({ arguments: [0], slots: [1], theorem: 'Site.Exec.Stack.Formals.binary' },
                 bodies[1].fetch(:integer_entry))
    assert_nil bodies.last.fetch(:integer_entry)
    check_projection(bodies)
    bodies.zip(%w[@addr addr prefixlen]).each do |row, name|
      assert row.fetch(:branch)
      assert row.fetch(:size_changed)
      check_inputs(row.fetch(:entry).fetch(:claims), name)
      first, second = row.fetch(:on_each_visit)
      [first, second].each do |visit|
        source = visit.fetch(:numeric_source)
        assert_equal(name == '@addr' ? 'instance' : 'local', source.fetch(:kind))
        assert_operator source.fetch(:pc), :<, visit.fetch(:before).first
        name == 'addr' ? assert_equal(0, source.fetch(:argument)) : assert_nil(source.fetch(:argument))
      end
      if name == 'prefixlen'
        [first, second].each do |visit|
          source = visit.fetch(:numeric_source)
          assert_equal 'assigned', source.fetch(:via)
          assert_equal(%w[mask to_i], source.fetch(:stores).map { |op| op.fetch(:subject) })
          assert_equal [168, 188], source.fetch(:must_raise)
        end
      end
      assert_equal [NUMBER, "number:#{name}"], first.fetch(:requires)
      assert_equal first.fetch(:requires), second.fetch(:requires)
      assert_equal first.fetch(:before).first, first.fetch(:after).first
      assert_equal second.fetch(:before).first - 1, second.fetch(:after).first
      assert_equal [NUMBER, NUMBER], row.fetch(:rules)
    end
  end

  def check_projection(bodies)
    assert_equal([[], [0], [0]], bodies.map { |body| body.dig(:entry, :inputs, :arguments) })
    assert_equal([[], [1], [4]], bodies.map { |body| body.dig(:entry, :inputs, :slots) })
  end

  def check_inputs(claims, name)
    assert_equal([NUMBER, NUMBER], claims.map { |claim| claim.fetch(:contract) })
    return unless name == 'prefixlen'

    claims.each do |claim|
      input = claim.fetch(:input)
      assert_equal [168, 188], input.fetch(:must_raise)
      mask, to_i = input.fetch(:assignments)
      assert_equal({ argument: 0, slot: 4 }, mask.fetch(:source))
      assert_equal 'to_i', to_i.fetch(:source).fetch(:subject)
    end
  end

  def check_handlers(bodies)
    assert_equal(['check', 'rescue in check', 'ensure in check'], bodies.map { |body| body.fetch(:label) })
    assert_equal([5, 2, 1], bodies.map { |body| body.fetch(:on_each_visit).size })
    parent = bodies.first
    proof = parent.fetch(:integer_entry)
    assert_equal 'Site.Exec.Stack.Captured.binary', proof.fetch(:theorem)
    assert_equal [0], proof.fetch(:arguments)
    assert_equal [1], proof.fetch(:slots)
    assert_equal(bodies.map { |body| body.fetch(:index) }.sort, proof.fetch(:scope).sort)
    assert_nil bodies[1].fetch(:integer_entry)
    assert_nil bodies[2].fetch(:integer_entry)
    assert_equal [[0, 0], [8, 7]], parent.fetch(:entries)
    assert parent.fetch(:handlers)
    site = parent.fetch(:on_each_visit).fetch(1)
    assert_equal [3, 5], site.fetch(:active)
    assert_equal [[38, 34], [49, 44]], site.fetch(:resume)
  end
end
