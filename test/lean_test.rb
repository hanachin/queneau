# frozen_string_literal: true

require_relative 'test_helper'

# Exercise the production transport and rollback paths without requiring Lake.
# Real checker tests live in lean_flow_check.rb.
class LeanTest < RepoTest
  SOURCE = "def f(x)\n  return local_variables\nend\n"
  COP = %w[--only Style/RedundantReturn].freeze

  def test_lean_cannot_be_bypassed_by_another_source_or_parser
    %w[--sources=ast,flow --ast --parsers=parse.y --ignore=vcall].each do |flag|
      assert_includes cli(flag, '--lean', '--preview', exit_code: 2), '--lean requires'
      assert_includes cli('--lean', flag, '--preview', exit_code: 2), '--lean requires'
    end
    assert_includes cli('--lean=', exit_code: 2), 'empty --lean path'
  end

  def test_guard_source_needs_lean_and_rejects_unrequested_protocol_replies
    assert_includes cli('--sources=guards', exit_code: 2), 'requires --lean'
    assert_includes cli('--lean', '--sources=guards', '--compare=node-ids', exit_code: 2), 'require iseq'
    controlled('puts index.to_s + ":guards:1"') do |program|
      project({ 'a.rb' => SOURCE }) do
        assert_includes cli("--lean=#{program}", *COP, '-j1', exit_code: 2), 'unexpected Lean checker'
        assert_empty git('status', '--porcelain')
      end
    end
  end

  def test_string_conversion_rejects_unknown_or_incompatible_options
    assume = '--assume=string-conversion'
    ['--assume=bogus', '--assume=string-conversion,', '--assume=,string-conversion'].each do |flag|
      assert_includes cli(flag, exit_code: 2), '--assume'
    end
    %w[--sources=ast --parsers=parse.y --compare=node-ids --compare=trace-events].each do |flag|
      assert_includes cli(assume, flag, exit_code: 2), '--assume'
      assert_includes cli(flag, assume, exit_code: 2), '--assume'
    end
    controlled('puts index.to_s + ":conversion-guards:1"') do |program|
      project({ 'a.rb' => SOURCE }) do
        assert_includes cli(assume, "--lean=#{program}", *COP, '-j1', exit_code: 2), 'conversion-guards controls'
      end
    end
    # Pass the whole-body probes so the fallback's own negative control runs.
    reply = <<~CODE
      if flag == #{Queneau::Lean::Checker::CONVERSION_GUARDS}
        puts index.to_s + (index == 4 ? ":conversion-guards:1" : ":no")
      else
        puts index.to_s + ":string-conversion:1"
      end
    CODE
    controlled(reply) do |program|
      project({ 'a.rb' => SOURCE }) do
        assert_includes cli("--lean=#{program}", *COP, '-j1', exit_code: 2), 'unexpected Lean checker'
        assert_includes cli(assume, "--lean=#{program}", *COP, '-j1', exit_code: 2), 'string-conversion controls'
        assert_empty git('status', '--porcelain')
      end
    end
  end

  def test_punctuation_in_global_names_survives_the_list_separator
    values = ['global-alias:$,:$OFS', 'global-alias:$OFS:$,', 'global-alias:$PID:$$', 'global-alias:$::$LOAD_PATH']
    assert_equal values, Queneau::Lean::Assumptions.parse(values.join(','))
    assert_equal(values, values.flat_map { |name| Queneau::Lean::Assumptions.parse(name) })
    assert_equal [4_194_304], Queneau::Lean::Assumptions.modes(values)
  end

  def test_file_number_matches_one_exact_path_and_requires_a_named_numeric_source
    checks = Queneau::Lean::Assumptions
    rule = 'numeric-predicates'
    term = 'file-number:lib/a.rb:i'
    same_block = 'block-number:lib/a.rb:run:xs.each:2:i'
    other_block = same_block.sub('a.rb', 'b.rb')
    valid = %w[file-number:lib/a.rb:i file-number:lib/a.rb:@n file-number:b.rb:i
               file-number:prime-0.1.4/lib/prime.rb:% file-number:lib/a.rb:[]]
    terms = checks.parse([rule, *valid, other_block].join(','))
    assert_equal [128], checks.modes(terms)
    assert_equal [128], checks.modes(checks.parse(valid.join(',')))
    assert_equal [128], checks.modes([term])
    assert_equal [128, 64], checks.modes([term, 'exception-construction'])
    assert_equal [64, 128], checks.modes([term, 'exception-construction', rule])
    assert_includes cli("--assume=#{term},number:j", exit_code: 2), rule
    assert_includes cli("--assume=#{term},#{other_block}", exit_code: 2), rule
    ['number:i', same_block].each do |overlap|
      args = ["--assume=#{term},#{rule}", "--assume=#{overlap}"]
      [args, args.reverse].each { |flags| assert_includes cli(*flags, exit_code: 2), 'overlapping' }
    end
    %w[/a.rb:x ../a.rb:x a/./b.rb:x a/../b.rb:x a//b.rb:x ./a.rb:x a.rb a.rb:x:y
       *.rb:x lib/a.rb: :x a.rb:@ a.rb:@@n a.rb:* a.rb:1x].each do |bad|
      assert_raises(Queneau::Error) { checks.parse("file-number:#{bad}") }
    end
    assert_raises(Queneau::Error) { checks.parse("#{term}\nwrong") }
  end

  def test_block_number_requires_the_rule_and_an_unambiguous_scope
    term = 'block-number:lib/a.rb:run:xs.each:2:i'
    assert_includes cli("--assume=#{term}", exit_code: 2), 'numeric-predicates'
    assert_includes cli("--assume=numeric-predicates,number:i,#{term}", exit_code: 2), 'overlapping'
    assert_includes cli("--assume=numeric-predicates,#{term}", '--assume=number:i', exit_code: 2), 'overlapping'
    %w[/a.rb:run:xs.each:2:i ../a.rb:run:xs.each:2:i lib/./a.rb:run:xs.each:2:i
       a.rb:run:xs.each:0:i a.rb:run:xs.each:02:i a.rb:run:xs.each:-1:i a.rb:run:xs.each:2:
       a.rb:run:each:2:i a.rb:run:xs.each:2:@i a.rb:run:xs.each:2:i:more].each do |scope|
      assert_includes cli("--assume=numeric-predicates,block-number:#{scope}", exit_code: 2), 'unknown --assume'
    end
    assert_raises(Queneau::Error) { Queneau::Lean::Assumptions.parse("#{term}\nwrong") }
  end

  def test_non_nil_names_for_reads_preserve_the_method_return_mode
    reads = %w[non-nil:@field non-nil:@@option non-nil:$job non-nil:const:X non-nil:local:x]
    assert_equal reads, Queneau::Lean::Assumptions.parse(reads.join(','))
    assert_equal [262_144], Queneau::Lean::Assumptions.modes(reads)
    assert_equal [32], Queneau::Lean::Assumptions.modes(['non-nil:x'])
  end

  def test_qualified_returns_distinguish_positional_arguments_and_literal_blocks
    entries = %w[non-nil:read/1 truthy:[]/2 non-false:visit/0/block non-nil:fetch/10/block
                 non-nil:+/1 non-false://1 truthy:[]=/2 non-nil:fetch/1/blockarg truthy:apply/0/blockarg]
    assert_equal entries, Queneau::Lean::Assumptions.parse(entries.join(','))
    assert_equal [32], Queneau::Lean::Assumptions.modes(entries)
    reads = %w[pure:[]/1 pure:fetch/2 pure:match?/1]
    assert_equal reads, Queneau::Lean::Assumptions.parse(reads.join(','))
    assert_equal [262_144], Queneau::Lean::Assumptions.modes(reads)
    %w[non-nil:a/0 non-nil:a/00/block truthy:foo/01 non-false:foo/block truthy:foo/1/block/1
       non-nil:@arg/1 non-nil:local:arg/0/block non-nil:foo/-1 pure:read/0/block pure:read/1/block
       pure:@x/1 pure:fetch/0 pure:[] pure:[]/01 unobserved-repeat:fetch/1 pure:read/0/blockarg
       non-nil:read/blockarg non-nil:read/1/blockarg/block non-nil:read/0/block/arg truthy:+ non-false:+++*/1
       non-nil:read/01/blockarg non-nil:read/-1/blockarg pure:+/1].each do |arg|
      assert_raises(Queneau::Error) { Queneau::Lean::Assumptions.parse(arg) }
    end
  end

  def test_boolean_results_require_the_exact_call_form
    forms = %w[boolean:ready? boolean:==/1 boolean:check/1 boolean:test/0/block boolean:test/0/blockarg]
    assert_equal forms, Queneau::Lean::Assumptions.parse(forms.join(','))
    assert_equal [32], Queneau::Lean::Assumptions.modes(forms)
    %w[boolean: boolean:ready?/0 boolean:ready?/01 boolean:local:x boolean:@property
       boolean:Foo.bar/1 boolean:check/0/kw/x boolean:ready?/block].each do |value|
      assert_raises(Queneau::Error) { Queneau::Lean::Assumptions.parse(value) }
    end
    %w[returns:ready?:String returns:ready?/0:String returns:Foo.ready?/0:String
       identity:Object:ready?].each do |value|
      assert_raises(Queneau::Error) { Queneau::Lean::Assumptions.validate([*forms, value]) }
    end
    assert_raises(Queneau::Error) { Queneau::Lean::Assumptions.validate(%w[boolean:to_s string-conversion]) }
    Queneau::Lean::Assumptions.validate([*forms, 'returns:ready?/1:String', 'returns:check/0:String',
                                         'returns:test:String', 'returns:check/1/kw/foo:Hash'])
  end

  def test_scoped_result_signatures
    forms = %w[returns:Hash.new/1:Hash returns:Array.new/1:Array returns:Hash.new/0/block:Hash
               returns:Hash.[]/0/kw/foo:Hash returns:read/1/block/kw/foo/bar:Thing
               returns:::Hash.new/1:Hash returns:Foo::Bar.new/1:Bar returns:::A::B.new/0:Factory
               returns:load/0:Foo returns:load/1:Bar returns:load/0/block:Bar
               returns:Integer/1/kw/exception=true:Integer returns:find/0/kw/cache=nil:Foo
               returns:find/0/kw/cache=true:Bar returns:find/0/kw/cache=false:Foo]
    assert_equal forms, Queneau::Lean::Assumptions.parse(forms.join(','))
    assert_equal [2_097_152], Queneau::Lean::Assumptions.modes(forms)
    %w[returns:foo.new/1:Hash returns:Hash.new:Hash returns:Hash.new/00:Hash
       returns:Hash.new/1/kw:Hash returns:Hash.new/1/kw/x/x:Hash returns:Hash.new/1/kw/:Hash
       returns:Hash.new/1/block/block:Hash returns:Hash.new/1/:Hash
       returns:Foo::bar.new/1:Hash returns:Foo:::Bar.new/1:Hash
       returns:::Hash.new/1:Hash,returns:new:Array returns:Foo::Bar.new/1:X,returns:Foo::Bar.new/1:Y
       returns:call/0/kw/name=:Foo returns:read/0/kw/name=foo:Foo returns:foo/1/kw/bar=1:Foo
       returns:call/0/kw/test=true/test=false:Foo returns:read/0/kw/a=true:X,returns:read/0/kw/a:Y
       returns:read/0/kw/a/b=false:X,returns:Foo.read/0/kw/a=true/b:Y
       returns:Hash.new/1:Hash,returns:new:Array returns:new/1:Array,returns:Hash.new/1:Hash
       returns:Hash.new/1:Hash,returns:Hash.new/1:Array returns:foo/0:X,identity:Y:foo
       identity:Y:foo,returns:Bar.foo/0:X returns:load:Other,returns:load/2:Foo].each do |list|
      assert_includes cli("--assume=#{list}", exit_code: 2), '--assume'
    end
  end

  def test_stable_reads_require_branch_polls_and_a_named_zero_argument_read
    poll = 'unobserved-branch-polls'
    %w[stable-read:query stable-read:local:x stable-read:@x stable-read:@@x
       stable-read:$x stable-read:const:Foo::Bar].each do |law|
      assert_includes cli("--assume=#{law}", exit_code: 2), poll
      assert_equal [Queneau::Lean::Assumptions::BRANCH_POLLS], Queneau::Lean::Assumptions.modes([law, poll])
    end
    %w[stable-read stable-read: stable-read:query/1 stable-read:local: stable-read:local:@x
       stable-read:self stable-read:const:bad].each do |law|
      assert_includes cli("--assume=#{poll},#{law}", exit_code: 2), '--assume'
    end
  end

  def test_nil_calls_name_an_exact_result_and_a_single_optional_symbol
    poll = 'unobserved-branch-polls'
    %w[nil-result:query:nil nil-result:query:true nil-result:query:false nil-result:query/sym/item?:false].each do |law|
      assert_includes cli("--assume=#{law}", exit_code: 2), poll
    end
    invalid = %w[nil-result:query:nil,nil-result:query:true
                 nil-result:query/sym/item:false,nil-result:query/sym/item:nil
                 nil-result:query:unknown nil-result:query:symbol:nil nil-result:query/sym/:false
                 nil-result:query/1:nil nil-result:query/sym/a/sym/b:nil nil-result:query/sym/a.b:nil
                 nil-result:query:false,truthy:query nil-result:query/sym/a:false,non-false:query/1
                 nil-result:query:nil,boolean:query nil-result:query:nil,non-nil:query
                 nil-result:query/sym/a:nil,returns:query/1:String nil-result:query:false,returns:query:String
                 nil-result:to_s:nil,string-conversion nil-result:nil?:false,nil-comparison]
    invalid.each do |law|
      assert_includes cli("--assume=#{poll},#{law}", exit_code: 2), '--assume'
    end
  end

  def test_assumption_syntax_and_dependencies
    %w[returns non-nil: truthy:@field! non-false:a:b exception:MyError number:amount string:arg utf8:name
       sync-yield sync-yield: sync-yield:foo:bar yield-truthy:each:x yield-non-false:visit:x
       sync-yield:each,yield-non-false:visit:x sync-yield:each,yield-truthy:each:@name
       sync-yield:each,yield-truthy:each:x! sync-yield:each,yield-non-false:each:
       closed-captures closed-captures:foo closed-captures,pure:source
       unobserved-repeat unobserved-repeat: unobserved-repeat:@foo unobserved-repeat:$FOO
       unobserved-repeat:local:x unobserved-repeat:foo:bar
       pure pure: pure:local:x pure:foo:bar pure:@ pure:$ pure:@@1 pure:const:foo pure:const:Foo::
       repeated-read non-false:local: non-false:local:X truthy:const:bad$x non-nil:@field! non-nil:local:X
       identity identity:String identity:integer:to_i identity:NilClass:itself identity:Array:to_a:extra
       returns:to_s returns:to_s:foo returns:to_s:FalseClass returns:to_i:Integer,returns:to_i:Float
       identity:Integer:itself,returns:itself:String returns:itself:String,identity:Integer:itself
       returns:@foo:String identity:TrueClass:itself identity:Foo:some$thing
       integer-order integer-order: integer-order:x:foo integer-order:$foo integer-order:@@n
       returns:count:String,integer-order:count integer-order:count,returns:count:String
       global-alias global-alias:$FOO global-alias:FOO:$BAR global-alias:$!:$! global-alias:$@:$
       global-alias:$A:$B:x global-alias:$~:FOO global-alias:$x[]:$y global-alias:$foo:$bar:baz
       method-alias method-alias:Integer method-alias:Integer:day method-alias:Integer:day:
       method-alias:Integer:day:day method-alias:Numeric:day:days method-alias:Integer:day:days:extra
       method-alias:Array:push:<< method-alias:Integer:day:$name
       numeric-predicates,number: exception-construction,exception:foo non-nil:bad/name].each do |list|
      assert_includes cli("--assume=#{list}", exit_code: 2), '--assume'
    end
    assert_includes cli("--assume=non-nil:x\nunsafe", exit_code: 2), '--assume'
    assert_includes cli('--assume=numeric-predicates', '--compare=trace-events', exit_code: 2), '--assume'
  end

  def test_missing_program_or_invalid_self_test_stops_before_reading_input
    assert_includes cli('--lean=/missing/queneau-flow-check', exit_code: 2), '/missing/queneau-flow-check'
    helper('puts "1:invalid"') do |program|
      assert_includes cli("--lean=#{program}", exit_code: 2), 'invalid Lean checker reply'
    end
    helper('puts index.to_s + ":iseq:0"') do |program|
      assert_includes cli("--lean=#{program}", exit_code: 2), 'negative control'
    end
  end

  def test_failed_reply_is_fatal_without_retry_or_partial_writes
    ['exit 0', 'puts "wrong"', 'puts "1:invalid"', 'puts index.to_s + ":error:invalid"'].each do |reply|
      controlled(reply) do |program|
        project({ 'a.rb' => SOURCE, 'b.rb' => SOURCE }) do
          error = cli("--lean=#{program}", *COP, '-j2', exit_code: 2)
          assert_includes error, 'Lean checker'
          assert_empty git('status', '--porcelain')
        end
      end
    end
  end

  def test_checker_timeout_is_bounded
    helper('sleep 60') do |program|
      error = assert_raises(Queneau::Error) { Queneau::Lean::Checker.new(program, timeout: 0.3) }
      assert_includes error.message, 'timed out'
    end
  end

  def test_a_failed_shutdown_does_not_report_a_verified_commit
    controlled('puts index.to_s + ":iseq:0"', 'exit 1') do |program|
      project({ 'a.rb' => SOURCE }) do
        File.write('a.rb', SOURCE.sub('return ', ''))
        git('commit', '-qam', 'edit')
        out = StringIO.new
        err = StringIO.new
        assert_equal 2, Queneau::CLI.run(["--lean=#{program}", '--verify'], out: out, err: err)
        assert_empty out.string
        assert_includes err.string, 'Lean checker exited unsuccessfully'
      end
    end
  end

  def test_a_failed_shutdown_does_not_publish_files_stdout_or_commits
    ['exit 1', 'puts "unexpected extra output"'].each do |ending|
      controlled('puts index.to_s + ":iseq:0"', ending) do |program|
        project({ 'a.rb' => SOURCE }) do
          head = git('rev-parse', 'HEAD')
          [[], ['--commit'], ['--commit=all', '--branch', 'cleanup']].each do |flags|
            error = cli("--lean=#{program}", *COP, '-j1', *flags, exit_code: 2)
            assert_includes error, 'Lean'
            assert_equal head, git('rev-parse', 'HEAD')
            assert_empty git('branch', '--list', 'cleanup')
            assert_empty git('status', '--porcelain')
          end
          out = StringIO.new
          args = ["--lean=#{program}", *COP, '-j1', '-']
          assert_equal 2, Queneau::CLI.run(args, out: out, input: StringIO.new(SOURCE), err: StringIO.new)
          assert_empty out.string
        end
      end
    end
  end

  private

  def controlled(reply, ending = '', &)
    helper(<<~CODE, ending, &)
      case index
      when 1 then puts '1:iseq:0'
      when 2 then puts '2:no'
      when 3 then puts '3:flow:1'
      else #{reply}
      end
    CODE
  end

  def helper(reply, ending = '')
    Dir.mktmpdir('checker') do |dir|
      program = File.join(dir, 'checker with spaces')
      File.write(program, <<~RUBY)
        #!#{RbConfig.ruby}
        $stdout.sync = true
        names = RubyVM::INSTRUCTION_NAMES.take_while { |op| !op.start_with?('trace_') }
        puts 'ibf-v1 ' + names.join(' ')
        $stdin.binmode.each_line.with_index(1) do |line, index|
          id, flag, left, _, right, = line.split.map(&:to_i)
          abort unless id == index && $stdin.read(left).start_with?("YARB") && $stdin.read(right).start_with?("YARB")
          #{reply}
        end
        #{ending}
      RUBY
      File.chmod(0o700, program)
      yield program
    end
  end
end
