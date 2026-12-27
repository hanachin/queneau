# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/classify'
require_relative '../tool/cop_audit/optimizations'
require_relative '../tool/cop_audit/remaining'
require_relative '../tool/cop_audit/literal_aliases'
require_relative '../tool/cop_audit/report'

class CopAuditTest < RepoTest
  def test_classification_deduplicates_specs_but_retains_real_offense_locations
    classifier = CopAudit::Classifier.new
    row = { cop: 'Example/Custom', safe: false, versions: ['def f(x) = x', 'def f(y) = y'] }
    result = classifier.classify(row.dup)
    assert_equal 'accepted', result[:status]
    assert_includes result[:blocked], 'local-variable-names'
    assert_includes result[:blocked], 'ast'
    assert_nil classifier.classify(row.merge(engine: 'parser_whitequark'))
    assert classifier.classify(row.merge(safe: true))
    assert classifier.classify(row.merge(cop: 'Example/Other'))
    assert classifier.classify(row.merge(path: 'test.rb', line: 1))
    assert classifier.classify(row.merge(path: 'test.rb', line: 2))
  end

  def test_alias_candidates_use_the_loaded_methods_without_evaluating_the_input
    audit = CopAudit::LiteralAliases
    text = "raise '実行禁止'; [].size"
    item = audit.compare(text, text.sub('size', 'length'))
    assert_equal({ receiver: 'Array', names: %i[size length], lookup: 'same_definition' }, item)
    assert_equal 'different', audit.compare('[1].first', '[1].last').fetch(:lookup)
    assert_equal 'unavailable', audit.compare('1.no_method_a', '1.no_method_b').fetch(:lookup)
    assert_nil audit.compare('x.size', 'x.length')
    assert_nil audit.compare('[1].size', '[2].length')
    assert_nil audit.compare('[].size', '[].length # new')
    assert_nil audit.compare('1.', '1.length')
  end

  def test_comparison_variants_do_not_change_the_default
    assert_equal 'vcall', category('unknown', 'unknown()')
    assert_equal 'methods', category('obj.x', 'obj.y')
    assert_equal 'operands', category('p :x', 'p :y')
    assert_equal 'globals', category('p $1', 'p $2')
    assert_equal 'unoptimized', category("var ||= begin\n  foo bar\nend\n", "var ||= foo bar\n\n")
    comment = classify("p 1 # x\n", "p 1 # y\n")
    assert_equal 'comments', comment[:category]
    assert_equal 'prism_ast', comment[:without_comments]
    assert_equal 'unsupported', category('def (', 'p 1')
  end

  def test_metadata_differences_that_are_absent_from_iseq_to_a
    assert_equal 'anonymous_rest', category('def f(*args) = g(*args)', 'def f(*) = g(*)')
    assert_equal 'anonymous_kwrest', category('def f(**kw) = g(**kw)', 'def f(**) = g(**)')
    assert_equal 'local_states', category('def f; x = x = work; end', 'def f; x = work; end')
  end

  def test_disabling_one_optimization_can_match_where_disabling_all_does_not
    source = "if x && !(1 && a) && y && z\n  work\nend\n"
    after = source.sub('1 && a', 'a')
    assert_nil classify(source, after)[:unoptimized]
    matches = CopAudit::Optimizations.new('example.rb', source).matches(after)
    assert_equal({ operands_unification: 'prism_iseq' }, matches)
  end

  def test_binary_fixtures_and_intermediate_revisions
    binary = ["\xC0".b, 'x'].map { |text| [text].pack('m0') }
    row = CopAudit::Classifier.new.classify(cop: 'Example/Binary', safe: false, versions_b64: binary)
    assert_equal 'unsupported', row[:status]
    assert JSON.generate(row).valid_encoding?
    assert_equal %w[prism_ast ISeq], classify('"x"', "'x'", "'y'")[:steps]
  end

  def test_real_log_replay_and_report_preserve_distinct_offenses
    project({ 'script.rb' => "p $1\np $2\n" }) do
      rows = cli('--preview', '--only', 'Style/PerlBackrefs')
      File.write('log.jsonl', rows.map { |row| JSON.generate(row) }.join("\n"))
      buffer = StringIO.new
      CopAudit::Remaining.new.extract('log.jsonl', buffer)
      samples = buffer.string.lines.map { |line| JSON.parse(line, symbolize_names: true) }
      assert_equal([1, 2], samples.map { |sample| sample[:line] })
      results = samples.map { |sample| CopAudit::Classifier.new.classify(sample) }
      output = StringIO.new
      CopAudit::Report.new(results).write(output)
      summary = output.string.lines.map { |line| JSON.parse(line) }.find { |row| row['cop'] == 'Style/PerlBackrefs' }
      assert_equal 2, summary['held']
      File.write('script.rb', 'p 1')
      assert_raises(ArgumentError) { CopAudit::Remaining.new.extract('log.jsonl', StringIO.new) }
    end
  end

  private

  def classify(*versions)
    CopAudit::Classifier.new.classify(cop: 'Example/Rewrite', safe: true, versions: versions)
  end

  def category(*)
    classify(*)[:category]
  end
end
