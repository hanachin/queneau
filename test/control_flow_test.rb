# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/flow_audit'
require_relative '../tool/cop_audit/remaining'

class ControlFlowTest < RepoTest
  RULES = CopAudit::ControlFlow::RULES
  VARIANTS = [false, true].repeated_permutation(3).to_a.freeze

  # Only run the fixed templates built by #variant, never audit inputs.
  class Recorder
    def run(outer, inner, fail_at)
      @calls = []
      @fail_at = fail_at
      [@calls, :returned, f(outer, inner)]
    rescue RuntimeError => e
      [@calls, e.class, e.message]
    end

    def note(value)
      @calls << value
      raise "call #{@fail_at}" if @calls.size == @fail_at

      value
    end
  end

  def test_all_subsets_and_orders_of_three_source_edits
    # Each edit changes the inner tail, the outer tail, or explicit returns.
    variants = VARIANTS.map { |bits| variant(*bits) }
    assert_equal [RULES], matches(variants.first, variants.last)
    variants.combination(2) do |left, right|
      sets = matches(left, right)
      assert_includes sets, RULES
      assert_equal sets, matches(right, left)
      assert_equal CopAudit::ControlFlow::SUBSETS.select { |s| (sets.first - s).empty? }, sets
    end
    variants.each { |s| assert_empty matches(s, s.gsub('note(2)', 'note(1)')) }
  end

  def test_call_order_results_and_exceptions_across_variants
    inputs = [true, false, nil, 0]
    cases = inputs.product(inputs, [nil, 1, 2, 3])
    results = VARIANTS.map do |bits|
      fixture = Class.new(Recorder)
      fixture.class_eval(variant(*bits))
      cases.map { |args| fixture.new.run(*args) }
    end
    results.drop(1).each { |result| assert_equal results.first, result }
  end

  def test_return_only_needs_unreachable_code_elimination
    assert_equal [:dead], matches('def f; return 42; end', 'def f; 42; end').first
    assert_empty matches('def f; return 42; end', 'def f; 41; end')
  end

  def test_rejects_site_state_and_changes_to_conditions_or_call_operands
    example = <<~'RUBY'
      def f(x); if x; s = "a"; /#{s}/o; else; s = "b"; /#{s}/o; end; end
    RUBY
    moved = <<~'RUBY'
      def f(x); if x; s = "a"; else; s = "b"; end; /#{s}/o; end
    RUBY
    assert_empty matches(example, moved)
    assert_empty matches('x && x.foo', 'x&.foo')
    assert_empty matches('if c; a; else; b; end', 'unless c; a; else; b; end')
    assert_empty matches('if c; k; else; k; end', 'if c; else; end; k()')
    assert_empty matches('if c; k(0); else; k(1); end', 'if c; else; end; k(0)')
    assert_empty matches('def f; x = x = work; end', 'def f; x = work; end')
    assert_empty matches('1.0 / 0.0', '1.0 / -0.0')
  end

  def test_unsupported_entry_points_and_cycles
    ['def f(a = work); return a; end', 'def f; return work; rescue; nil; end',
     'def f; while work; run; end; return 42; end'].each do |source|
      assert_equal({ matches: [], stopped_at: :unsupported }, compare(source, source.sub('return ', '')))
    end
  end

  def test_batch_matches_but_neither_half_does
    source = <<~RUBY
      def f(x)
        if x
          note(0)
        else
          note(1)
          note(0)
        end
      end
    RUBY
    project({ 'sample.rb' => source }) do
      rows = cli('--preview', '--only', 'Style/IdenticalConditionalBranches')
      File.write('preview.jsonl', rows.map(&:to_json).join("\n"))
      separate = samples(false)
      assert_equal 2, separate.size
      separate.each { |row| assert_equal :graph, row.fetch(:stopped_at) }
      together = samples(true)
      assert_equal 1, together.size
      assert_equal 2, together.first[:count]
      assert_equal %i[flip tail], together.first.fetch(:matches).first
      assert_equal source, File.read('sample.rb')
    end
  end

  def test_comments_veto_a_cfg_match_and_steps_are_independently_checked
    a = 'def f; return 42; end'
    b = 'def f; 42; end'
    audit = CopAudit::FlowAudit.new
    assert_equal({ baseline: 'comments' }, audit.compare(a, "#{b} # new", 'f.rb'))
    row = audit.analyze(cop: 'Example', safe: false, versions: [a, b.sub('42', '99'), b])
    assert_equal [:dead], row[:matches].first
    assert(row[:steps].all? { |step| step.fetch(:matches).empty? })
  end

  def test_ast_rejects_the_sign_change_before_a_flow_match
    versions = ['def f; return 0.0; end', 'def f; return -0.0; end', 'def f; -0.0; end']
    row = CopAudit::FlowAudit.new.analyze(path: 'sample.rb', versions: versions)
    assert_equal 'ISeq', row[:steps].first[:baseline]
    assert_empty row[:steps].first.fetch(:matches)
    assert_equal [:dead], row[:steps].last[:matches].first
    assert_empty row.fetch(:matches)
  end

  def test_nested_conditional_preserves_short_circuiting
    source = 'if a; if b ? c : d; run; end; end'
    assert_empty matches(source, 'if a && b ? c : d; run; end')
    assert_includes matches(source, 'if a && (b ? c : d); run; end'), RULES
  end

  private

  def samples(batch)
    out = StringIO.new
    CopAudit::Remaining.new.extract('preview.jsonl', out, batch: batch)
    audit = CopAudit::FlowAudit.new
    out.string.lines.map { |line| audit.analyze(JSON.parse(line, symbolize_names: true)) }
  end

  def compare(left, right)
    pair = [left, right].map { |s| CopAudit::ControlFlow.capture(s, 'example.rb') }
    CopAudit::ControlFlow.compare(*pair)
  end

  def matches(left, right)
    compare(left, right).fetch(:matches)
  end

  def variant(inner, outer, implicit)
    first = if inner
              'if b; else; note(1); end; note(0)'
            else
              'if b; note(0); else; note(1); note(0); end'
            end
    last = implicit ? 'note(2)' : 'return note(2)'
    body = if outer
             "if a; #{first}; else; note(1); end; #{last}"
           else
             "if a; #{first}; #{last}; else; note(1); #{last}; end"
           end
    "def f(a, b); #{body}; end"
  end
end
