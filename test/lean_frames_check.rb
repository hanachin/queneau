# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/mri/frame_moves'
require_relative '../tool/flow_check/mri/return_interrupt'

class LeanFramesTest < RepoTest
  BIN = File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__).freeze
  LEAN = "--lean=#{BIN}".freeze
  SOURCES = '--sources=iseq,flow,guards'
  ONLY = '--only=Style/ParallelAssignment,Style/RedundantReturn'
  SOURCE = <<~RUBY
    def f(x, y)
      a, b = x, y
      return [a, b]
    end
  RUBY
  DEST = SOURCE.sub('a, b = x, y', "a = x\n  b = y").sub('return ', '').freeze

  def both(left, right)
    compiled = [left, right].map do |text|
      Queneau::Lean::Binary.compile("def f(x,y,z=4); #{text}; end", 'a.rb')
    end
    checker = Queneau::Lean::Checker.new(BIN)
    [compiled, compiled.reverse].each do |pair|
      input = Queneau::Lean::Pending.new(*pair, 8, %w[iseq flow guards])
      yield checker.compare(input), checker.guard_paths(input)
    end
    checker.finish!
  ensure
    checker&.close
  end

  def test_local_writes_and_return_compose_in_either_direction
    left = 'a,b=x,y; arr << a; m,n=b,z; return [a,b,m,n]'
    right = 'a=x; b=y; arr << a; m=b; n=z; [a,b,m,n]'
    reports = []
    both(left, right) do |result, paths|
      assert_equal 'prism_guards', result.matched_by
      assert_equal(%w[local-write local-write unreachable-tail], paths.map { |t| t.fetch('change') })
      reports << paths
    end
    reports.first.zip(reports.last).each do |forward, reverse|
      assert_equal forward.fetch('beforeOps'), reverse.fetch('afterOps')
      assert_equal forward.fetch('afterOps'), reverse.fetch('beforeOps')
      assert_equal forward.fetch('pcBefore'), reverse.fetch('pcAfter')
      assert_equal forward.fetch('record'), reverse.fetch('record')
    end
    first = reports.first.first
    assert_equal(%w[getlocal_WC_0 swap setlocal_WC_0], first.fetch('beforeOps').map { |op| op.fetch('op') })
    assert_equal(%w[setlocal_WC_0 getlocal_WC_0], first.fetch('afterOps').map { |op| op.fetch('op') })
    refute_equal first.fetch('slot'), first.dig('beforeOps', 0, 'slot')
    assert_equal(%w[leave putnil leave], reports.first.last.fetch('beforeOps').map { |op| op.fetch('op') })
  end

  def test_retained_calls_loops_and_handlers
    [
      'a,b=source(x),y; [a,b]', 'a,b=x,nil; [a,b]', 'a,b=x,y; R.new(a); b',
      'while go; a,b=x,y; detail(a,b); end; b',
      'begin; a,b=x,y; detail(a,b); ensure; save(a,b); end',
      'a,b=x,y; work(a,b); rescue; [a,b]'
    ].each do |input|
      output = input.sub(/a,b=([^,]+),(\w+)/, 'a=\1; b=\2')
      both(input, output) do |result, paths|
        assert_equal 'prism_guards', result.matched_by, input
        assert_equal 'local-write', paths.fetch(0).fetch('change')
      end
    end
  end

  def test_the_instrumented_mri_runs_the_accepted_pairs
    checker = Queneau::Lean::Checker.new(BIN)
    FrameMoves::BODIES.each_key do |kind|
      versions = 2.times.map do |side|
        Queneau::Lean::Binary.compile(FrameMoves.source(kind, side), FrameMoves::PATH)
      end
      input = Queneau::Lean::Pending.new(*versions, 8, %w[iseq flow guards])
      assert_equal 'prism_guards', checker.compare(input).matched_by, kind
      assert_includes checker.guard_paths(input).map { |step| step.fetch('change') }, 'local-write', kind
    end
    checker.finish!
  ensure
    checker&.close
  end

  def test_never_discard_an_old_read_a_result_or_an_observable_operation
    [
      ['a=1; a,b=x,a; [a,b]', 'a=1; a=x; b=a; [a,b]'],
      ['a=1; a,b=x,read; [a,b]', 'a=1; a=x; b=read; [a,b]'],
      ['@type,@children=x.to_sym,y.to_a.freeze; self', '@type=x.to_sym; @children=y.to_a.freeze; self'],
      ['@real,@label=x,y.to_s; self', '@real=x; @label=y.to_s; self'],
      ['a,b=x,y', 'a=x; b=y'],
      ['a,b=x,y; work(a,b)', 'a=x; b=y; work(b,a)'],
      ['a,b=x,y; R.new(a); b', 'a=x; b=y; R.new(b); b'],
      ['a,b=x,y; work; rescue; a', 'a=x; b=y; work; rescue; b'],
      ['if x; a=y; else; a=z; end; a', 'a=if x; y; else; z; end; a']
    ].each do |left, right|
      both(left, right) do |result, paths|
        assert_equal 'ISeq', result.reason, left
        assert_nil paths
      end
    end
  end

  def test_the_global_write_stays_after_the_reordered_local_write
    left = 'v,$VERBOSE=$VERBOSE,nil; work; ensure; $VERBOSE=v'
    right = 'v=$VERBOSE; $VERBOSE=nil; work; ensure; $VERBOSE=v'
    both(left, right) do |result, paths|
      assert_equal 'prism_guards', result.matched_by
      assert_equal(['putnil'], paths.map { |step| step.fetch('producer') })
    end
    both(left, right.sub('nil', 'true')) do |result, paths|
      assert_equal 'ISeq', result.reason
      assert_nil paths
    end
  end

  def test_parent_slots_are_recomputed_at_each_block_entry
    both('b=nil; 2.times { a,b=x,y; visit(a,b) }; b', 'b=nil; 2.times { a=x; b=y; visit(a,b) }; b') do |result, paths|
      assert_equal 'prism_guards', result.matched_by
      read = paths.first
      assert_equal 'getlocal_WC_1', read.fetch('producer')
      refute_equal read.fetch('record'), read.fetch('parent')
      assert_equal read.fetch('parent'), read.fetch('nextWrite').fetch('record')
      refute_equal read.fetch('readSlot'), read.fetch('nextWrite').fetch('slot')
    end
    both('[0].each { |p| a,b=p,x; [a,b] }', '[0].each { |p| a=p; b=x; [a,b] }') do |result, paths|
      assert_equal 'prism_guards', result.matched_by
      assert_equal paths.first.fetch('record'), paths.first.fetch('nextWrite').fetch('record')
    end
  end

  def test_do_not_move_an_outer_write_or_follow_a_second_parent
    [
      ['a=nil; 2.times { a,b=x,y; use(a,b) }', 'a=nil; 2.times { a=x; b=y; use(a,b) }'],
      ['2.times { 2.times { a,b=x,y; use(a,b) } }', '2.times { 2.times { a=x; b=y; use(a,b) } }'],
      ['b=nil; 2.times { a,b=x,y; use(a,b) }', 'b=nil; 2.times { a=x; b=z; use(a,b) }'],
      ['2.times { a,b=x,y }', '2.times { a=x; b=y }']
    ].each do |left, right|
      both(left, right) do |result, paths|
        assert_equal 'ISeq', result.reason, left
        assert_nil paths
      end
    end
  end

  def test_the_combined_file_is_verified_from_both_endpoints
    project({ 'a.rb' => SOURCE }) do
      flags = [LEAN, SOURCES, '--explain']
      %w[cop all].each do |mode|
        run = cli(*flags, ONLY, '-j2', "--commit=#{mode}", "--branch=#{mode}")
        assert_equal(mode == 'cop' ? 2 : 1, run.last.fetch(:commits))
        assert_equal DEST.chomp, git('show', "#{mode}:a.rb")
        verified = cli(*flags, '-j1', "--verify=#{mode}", "main..#{mode}")
        assert_equal(run.last.fetch(:commits), verified.count { |r| r[:event] == 'verified' })
        proof = cli(*flags, '--verify=all', "main..#{mode}").first.dig(:explanation, :'a.rb', 0, :proof)
        assert_equal 'internal', proof.fetch(:kind)
        refute proof.key?(:assume)
        assert_equal(%w[local-write unreachable-tail], proof.fetch(:paths).map { |p| p.fetch(:change) })
      end
      [[], [SOURCES, '--compare=trace-events'], [SOURCES, '--compare=node-ids']].each do |extra|
        error = cli(LEAN, *extra, '--verify=all', 'main..all', exit_code: 2)
        assert_includes error, 'verification failed'
      end
      assert_equal SOURCE, File.read('a.rb')
      assert_empty git('status', '--porcelain')
    end
  end

  def test_return_inside_rescue_may_change_where_an_interrupt_is_handled
    project({ 'a.rb' => ReturnInterrupt::BEFORE }) do
      [[], [LEAN, SOURCES]].each do |extra|
        rows = cli(*extra, '--preview', '--only=Style/RedundantReturn', '-j1')
        assert_equal 'held', rows.find { |r| r[:event] == 'decision' }.fetch(:status)
      end
      RuboCop::PathUtil.reset_pwd
      options = %w[-a --only Style/RedundantReturn --no-parallel --cache false -f json --out report.json a.rb]
      assert_equal 0, RuboCop::CLI.new.run(options)
      edit = JSON.parse(File.read('report.json')).fetch('files').first.fetch('offenses').first
      assert edit.fetch('corrected')
      assert edit.fetch('correction').fetch('safe')
      assert_equal ReturnInterrupt::AFTER, File.read('a.rb')
      assert_equal :caught, ReturnInterrupt.trace(ReturnInterrupt::BEFORE)
      assert_equal :escaped, ReturnInterrupt.trace(File.read('a.rb'))
    end
  end
end
