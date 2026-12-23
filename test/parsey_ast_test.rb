# frozen_string_literal: true

require_relative 'test_helper'

class ParseyASTTest < Minitest::Test
  def compare(before, after, **)
    Queneau::Verifier.new(before, 'test.rb', sources: %w[ast], parsers: %w[parse.y], **).compare(after)
  end

  def test_parsey_matches_its_own_tree_and_checks_the_actual_values
    old = 'def defaults = { :limit => 10 }'
    new = 'def defaults = { limit: 10 }'
    assert_equal 'parsey_ast', compare(old, new).matched_by
    assert_equal 'AST', compare(old, new.sub('10', '11')).reason
    assert_equal 'AST', compare(old, new.sub('limit', 'offset')).reason
    assert_equal 'AST', Queneau::Verifier.new(old, 'test.rb', sources: %w[ast], parsers: %w[prism]).difference(new)
    assert_equal 'comments', compare(old, "#{new} # changed").reason
    assert_equal 'syntax error', compare(old, "#{new}(").reason
  end

  def test_parsey_distinguishes_positional_hashes_from_keyword_arguments
    ['label: 1', '**h', '{ x: 2 } => 3', 'a: 1, **h'].each do |body|
      keyword = "f(#{body})"
      positional = "f({#{body}})"
      assert_equal 'AST', compare(keyword, positional).reason
      assert_equal 'AST', compare(positional, keyword).reason
      assert_equal 'parsey_ast', compare(positional, "f({\n  #{body}\n})").matched_by
    end
  end

  def test_parsey_preserves_regexp_options_signed_zero_and_scope
    [['/x/i', '/x/'], ['/x/n', '/x/'], ["/\#{x}/i", "/\#{x}/"],
     ['0.0', '-0.0'], ['def f(x) = 1', 'def f(y) = 1'],
     ['f(1)', 'f(1.0)'], ['price', 'price()'], ['a&.b', 'a.b']].each do |left, right|
      assert_equal 'AST', compare(left, right).reason, left
    end
  end

  def test_directive_effects_are_checked_when_the_comment_moves
    [['frozen_string_literal: true', 'p "x"'], ['frozen_string_literal: false', 'p "x"'],
     ['shareable_constant_value: literal', 'A = ["x"]']].each do |directive, code|
      first = "# #{directive}\n#{code}\n"
      last = "#{code}\n# #{directive}\n"
      assert_equal 'AST', compare(first, last).reason
      assert_equal 'ISeq', Queneau::Verifier.new(first, 'test.rb').difference(last)
      assert_equal 'parsey_ast', compare(first, "\n#{first}").matched_by
    end
  end

  def test_positions_and_line_values_are_independent
    before = 'p "前", __LINE__'
    after = "\n  #{before}"
    assert_equal 'parsey_ast', compare(before, after).matched_by
    assert_equal 'line-numbers', compare(before, after, compare_line_numbers: true).reason
    assert_equal 'AST', compare(before, before.sub('__LINE__', '1')).reason
  end
end
