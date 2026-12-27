# frozen_string_literal: true

require_relative 'test_helper'

class SourceOrderTest < Minitest::Test
  class RecordingVerifier < Queneau::Verifier
    def attempts
      @attempts ||= []
    end

    def captures
      @captures ||= []
    end

    private

    def ast_match?(candidate, parser)
      attempts << "#{parser}_ast"
      super
    end

    def bytecode_comparison(candidate, parser)
      attempts << "#{parser}_iseq"
      super
    end

    def capture(text, parser)
      captures << parser
      super
    end
  end

  def test_default_tries_only_prism_ast_then_prism_bytecode
    policy = Queneau::Verifier.policy
    assert_equal %w[ast iseq], policy[:sources]
    assert_equal %w[prism], policy[:parsers]
    assert_equal %i[prism], Queneau::Verifier.compilers(**policy)

    verifier = RecordingVerifier.new("def f\n  return 42\nend", 'sample.rb')
    assert_equal 'ISeq', verifier.difference("def f\n  42\nend")
    assert_equal %w[prism_ast prism_iseq], verifier.attempts
    assert_equal %i[prism prism], verifier.captures
  end

  def test_first_match_skips_later_parsers_and_sources
    default = RecordingVerifier.new('p 42', 'sample.rb')
    assert_equal 'prism_ast', default.compare('p  42').matched_by
    assert_equal %w[prism_ast], default.attempts
    assert_empty default.captures

    ast = RecordingVerifier.new('{ :a => 1 }', 'sample.rb', sources: %w[ast], parsers: %w[prism parse.y])
    assert_equal 'parsey_ast', ast.compare('{ a: 1 }').matched_by
    assert_equal %w[prism_ast parsey_ast], ast.attempts
    assert_equal 'AST', ast.difference('{ a: 2 }')
    assert_empty ast.captures
  end

  def test_source_order_is_outermost_and_parser_order_restarts_for_each_source
    verifier = RecordingVerifier.new('p 1', 'sample.rb', sources: %w[iseq ast], parsers: %w[parse.y prism])
    assert_equal 'ISeq', verifier.difference('p 2')
    assert_equal %w[parsey_iseq prism_iseq parsey_ast prism_ast], verifier.attempts
    assert_equal %i[parsey parsey prism prism], verifier.captures
  end

  def test_a_later_ast_comparison_cannot_erase_a_float_sign_change
    verifier = RecordingVerifier.new('+0.0', 'sample.rb', sources: %w[iseq ast], parsers: %w[prism parse.y])
    assert_equal 'ISeq', verifier.difference('-0.0')
    assert_equal %w[prism_iseq parsey_iseq prism_ast parsey_ast], verifier.attempts
  end

  def test_iseq_first_skips_ast_and_reuses_the_original
    verifier = RecordingVerifier.new('p 1', 'sample.rb', sources: %w[iseq ast])
    assert_equal 'prism_iseq', verifier.compare('p  1').matched_by
    assert_equal %w[prism_iseq], verifier.attempts
    assert_equal %i[prism prism], verifier.captures
    assert_equal 'prism_iseq', verifier.compare('p   1').matched_by
    assert_equal %i[prism prism prism], verifier.captures
  end

  def test_exact_and_flow_share_compilations_only_for_the_same_candidate_and_parser
    before = 'def f; return 42; end'
    verifier = RecordingVerifier.new(before, 'sample.rb', sources: %w[iseq flow])
    assert_equal 'prism_flow', verifier.compare('def f; 42; end').matched_by
    assert_equal %i[prism prism], verifier.captures
    assert_equal 'ISeq', verifier.difference('def f; 43; end')
    assert_equal %i[prism prism prism], verifier.captures
    assert_equal 'prism_iseq', verifier.compare(before).matched_by

    reversed = RecordingVerifier.new(before, 'sample.rb', sources: %w[flow iseq], parsers: %w[parse.y prism])
    assert_equal 'parsey_flow', reversed.compare(before).matched_by
    assert_equal %i[parsey parsey], reversed.captures
    assert_equal 'ISeq', reversed.difference('def f; 43; end')
    assert_equal %i[parsey parsey parsey prism prism], reversed.captures
  end

  def test_flow_can_reuse_the_first_projection_and_require_the_second
    before = "p __LINE__\ndef f; return 1; end"
    after = "\np __LINE__\ndef f; 1; end"
    verifier = RecordingVerifier.new(before, 'sample.rb', sources: %w[iseq flow])
    assert_equal 'prism_flow', verifier.compare(after).matched_by
    assert_equal 4, verifier.captures.size
  end

  def test_single_parser_is_used_for_both_versions
    source = "def answer\n  return 42\nend\n"
    candidate = source.sub('return ', '')
    strict = RecordingVerifier.new(source, 'sample.rb', parsers: %w[prism])
    assert_equal 'ISeq', strict.difference(candidate)
    assert_equal %w[prism_ast prism_iseq], strict.attempts
    assert_equal %i[prism prism], strict.captures
    parsey = RecordingVerifier.new(source, 'sample.rb', parsers: %w[parse.y])
    assert_equal 'parsey_iseq', parsey.compare(candidate).matched_by
    assert_equal %w[parsey_ast parsey_iseq], parsey.attempts
    assert_equal %i[parsey parsey], parsey.captures
  end

  def test_bytecode_checks_cannot_pass_by_ast_alone
    %i[compare_node_ids compare_trace_events].each do |option|
      verifier = RecordingVerifier.new('p 1', 'sample.rb', option => true)
      assert_equal 'prism_iseq', verifier.compare('p  1').matched_by
      assert_equal %w[prism_iseq], verifier.attempts
    end
  end
end
