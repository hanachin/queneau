# frozen_string_literal: true

require_relative 'test_helper'

class ExplanationTest < RepoTest
  MATERIAL = "if a and b\n  p \"ok\"\nend\n"
  BLOCKED = "if x = a and b\n  p 2\nend\n"
  STRICT = %w[--compare=node-ids --only Style/AndOr,Style/StringLiterals].freeze
  NAME = 'a.rb'
  EXAMPLES = { NAME => MATERIAL + BLOCKED, 'lib/語.rb' => MATERIAL, 'bad.rb' => "def (\n" }.freeze

  def normal(rows)
    rows.map { |r| r.except(:explanation) }
  end

  def run_io(*argv, input: '')
    out = StringIO.new
    err = StringIO.new
    status = Queneau::CLI.run(argv, input: StringIO.new(input), out: out, err: err)
    [status, out.string, err.string]
  end

  def test_explanations_preserve_decisions_and_order_including_partial_and_skipped
    project(EXAMPLES) do
      normal = cli('--preview', *STRICT, '-j1')
      verbose = cli('--preview', '--explain', *STRICT, '-j1')
      assert_equal normal, normal(verbose)
      assert_equal verbose, cli('--preview', *STRICT, '--explain', '-j2')
      steps = verbose.find { |r| r[:status] == 'partial' }.fetch(:explanation)
      assert_equal(%w[matched held], steps.map { |row| row[:status] })
      assert_equal steps.first[:after], steps.last[:before]
      assert_equal Digest::SHA256.hexdigest(EXAMPLES.fetch(NAME)), steps.first.fetch(:before)
      assert_equal 'prism_iseq', steps.first.fetch(:matched_by)
      assert_equal({ kind: 'comparison', parser: 'prism', engine: 'ruby', source: 'iseq' }, steps.first[:proof])
      assert_equal 'ISeq', steps.last.fetch(:reason)
      assert_equal 'comparison', steps.last.dig(:proof, :kind)
      assert_nil steps.last[:matched_by]
      skipped = verbose.find { |r| r[:event] == 'skipped' }
      assert_equal 'input', skipped.dig(:explanation, 0, :proof, :kind)
      assert_equal skipped[:reason], skipped.dig(:explanation, 0, :reason)
      refute_includes verbose.to_s, MATERIAL
    end
  end

  def test_series_reports_each_accepted_reference_once
    first = "p __LINE__\n"
    second = "\n#{first}"
    third = "\np 2\n"
    last = "\np 3\n"
    edits = { first => second, second => third, third => last }
    inspector = Object.new
    inspector.define_singleton_method(:propose) do |_path, text, _cop|
      Queneau::Inspector::Batch.new(edits.fetch(text, text), edits.key?(text) ? 1 : 0, false, nil)
    end
    selector = Queneau::Selector.new(inspector, 8, explain: Queneau::Explanation.new)
    result = selector.select(NAME, first, 'Test/Repeat')
    steps = result.explanation
    assert_equal 'partial', result.status
    assert_equal(%w[matched matched held], steps.map { |s| s[:status] })
    assert_equal(%w[ast iseq], steps.take(2).map { |s| s.dig(:proof, :source) })
    assert_equal([second, third, last].map { |s| Digest::SHA256.hexdigest(s) }, steps.map { |s| s[:after] })
    assert_equal 'ISeq', steps.last[:reason]
  end

  def test_explain_is_separate_from_source_and_patch
    project({ NAME => MATERIAL }) do
      [%w[--stdin a.rb], %w[--diff]].each do |mode|
        status, output, err = run_io(*STRICT, *mode, input: MATERIAL)
        other, detailed, log = run_io(*STRICT, '--explain', *mode, input: MATERIAL)
        assert_equal 0, status, err
        assert_equal status, other, log
        assert_equal output, detailed
        assert_includes log, '"explanation"'
        expected = err.lines.map { |line| JSON.parse(line, symbolize_names: true) }
        actual = log.lines.map { |line| JSON.parse(line, symbolize_names: true) }
        assert_equal expected, normal(actual)
      end
      assert_equal MATERIAL, File.read(NAME)
    end
  end

  def test_engine_and_parser_describe_the_actual_match
    project({ NAME => MATERIAL }) do
      [%w[prism ast], %w[parse.y iseq], %w[parse.y ast], %w[prism flow]].each do |parser, source|
        rows = cli('--preview', '--only', 'Style/StringLiterals', "--sources=#{source}", "--parsers=#{parser}",
                   '--explain')
        step = rows.find { |r| r[:event] == 'decision' }.fetch(:explanation).first
        assert_equal "#{parser.delete('.')}_#{source}", step[:matched_by]
        assert_equal({ kind: 'comparison', parser: parser, engine: 'ruby', source: source }, step[:proof])
      end
    end
  end

  def test_cop_verifies_each_parent_and_all_only_the_two_stored_endpoints
    trees = %w[cop all].map do |mode|
      project({ NAME => MATERIAL }) do
        initial = git('rev-parse', 'HEAD')
        report = cli(*STRICT, "--commit=#{mode}", '--explain', '-j2')
        assert_equal mode == 'cop' ? 2 : 1, report.last[:commits]
        target = git('rev-parse', 'HEAD')
        opts = ["--verify=#{mode}", "#{initial}..#{target}", '--compare=node-ids']
        verified = cli(*opts, '--explain', '-j1')
        assert_equal verified, cli(*opts, '--explain', '-j2')
        assert_equal cli(*opts), normal(verified)
        assert_equal report.last[:commits], verified.size
        assert_equal target, verified.first[:commit]
        assert_equal initial, verified.last[:base]
        checks = mode == 'cop' ? report.reverse.select { |row| row[:event] == 'step' } : [report.last]
        assert_equal(checks.map { |row| row.fetch(:explanation) }, verified.map { |row| row.fetch(:explanation) })
        verified.each do |row|
          step = row.dig(:explanation, NAME.to_sym).fetch(0)
          assert_equal 'matched', step[:status]
          assert_equal row.dig(:matched_by, NAME.to_sym), step.fetch(:matched_by)
          assert_equal digest_at(row[:base]), step[:before]
          assert_equal digest_at(row[:commit]), step[:after]
        end
        git('rev-parse', 'HEAD^{tree}')
      end
    end
    assert_equal trees.first, trees.last
  end

  def test_failed_verification_is_not_success_and_reports_the_held_pair
    project({ NAME => "p 1\n" }) do
      File.write(NAME, "p 2\n")
      git('commit', '-qam', 'change result')
      %w[cop all].each do |mode|
        status, out, err = run_io("--verify=#{mode}", '--explain')
        assert_equal 2, status
        assert_empty out
        row = JSON.parse(err.lines.first, symbolize_names: true)
        assert_equal 'verification_failed', row[:event]
        assert_equal git('rev-parse', 'HEAD'), row[:commit]
        assert_equal git('rev-parse', 'HEAD^'), row[:base]
        assert_equal 'held', row.dig(:explanation, NAME.to_sym, 0, :status)
        assert_equal 'ISeq', row.dig(:explanation, NAME.to_sym, 0, :reason)
        assert_includes err, 'verification failed'
      end
    end
  end

  private

  def digest_at(ref)
    Digest::SHA256.hexdigest(Queneau::Repository.open.git('show', "#{ref}:#{NAME}"))
  end
end
