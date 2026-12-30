# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/post_offenses'

class CopAuditPostTest < RepoTest
  PATH = 'sample.rb'
  YODA = 'Style/YodaCondition'
  NUMERIC = 'Style/NumericPredicate'
  SIGN = "def sign(sec)\n  0 > sec\nend\n"

  def test_an_overlapping_offense_is_still_present_after_an_exchange
    source = "# 例\n#{SIGN}"
    project({ PATH => source }) do
      file = prepare(source, YODA, NUMERIC)
      file.apply(YODA, proof(source, source.sub('0 > sec', 'sec < 0')))
      rows = file.finish.to_h { |row| [row.fetch(:cop), row] }
      assert_equal :applied, rows.fetch(YODA).fetch(:status)
      numeric = rows.fetch(NUMERIC)
      assert_equal [:remaining, '0 > sec', 'sec < 0', [YODA], [3, 3]],
                   numeric.fetch_values(:status, :source, :current, :touched_by, :location)
    end
  end

  def test_the_predicate_removes_both_reports_but_only_applies_one
    project({ PATH => SIGN }) do
      file = prepare(SIGN, YODA, NUMERIC)
      file.apply(NUMERIC, proof(SIGN, SIGN.sub('0 > sec', 'sec.negative?')))
      rows = file.finish.to_h { |row| [row.fetch(:cop), row] }
      assert_equal :applied, rows.fetch(NUMERIC).fetch(:status)
      assert_equal [:overlap, 'sec.negative?', [NUMERIC]], rows.fetch(YODA).fetch_values(:status, :current, :touched_by)
    end
  end

  def test_a_partial_edit_does_not_consume_an_identical_report_elsewhere
    source = SIGN + SIGN.sub('sign', 'second')
    project({ PATH => source }) do
      file = prepare(source, NUMERIC)
      file.apply(NUMERIC, proof(source, source.sub('0 > sec', 'sec.negative?')))
      rows = file.finish.to_h { |row| [row.fetch(:id), row.fetch(:status)] }
      assert_equal({ "#{PATH}:#{NUMERIC}:0" => :applied, "#{PATH}:#{NUMERIC}:1" => :remaining }, rows)
    end
  end

  def test_both_hashes_of_every_edit_are_required
    project({ PATH => SIGN }) do
      file = prepare(SIGN, NUMERIC)
      assert_raises(RuntimeError) { file.apply(NUMERIC, proof('wrong', SIGN)) }
      assert_raises(RuntimeError) { file.apply(NUMERIC, proof(SIGN, 'wrong')) }
      assert_equal SIGN, file.text
    end
  end

  def test_a_surrounded_expression_has_to_survive_in_exactly_one_place
    source = 'wrapper(argument)'
    buffer = Parser::Source::Buffer.new(PATH, source:)
    inner = Parser::Source::Range.new(buffer, 8, 16)
    outer = Parser::Source::Range.new(buffer, 0, source.length)
    span = CopAudit::OffenseSpan.new({ cop: NUMERIC }, inner)
    fix = Struct.new(:location, :cop_name).new(outer, YODA)
    assert_raises(RuntimeError) { span.adjust(source, outer, 'other', fix) }
    assert_raises(RuntimeError) { span.adjust(source, outer, 'argument, argument', fix) }
    text = 'x(argument)'
    span.adjust(source, outer, text, fix)
    assert_equal 'argument', span.report(:remaining, text).fetch(:current)
  end

  private

  def prepare(source, *cops)
    CopAudit::OffenseFile.new(PATH, source, Queneau::Inspector.new(cops))
  end

  def proof(before, after)
    { before: Digest::SHA256.hexdigest(before), after: Digest::SHA256.hexdigest(after) }
  end
end
