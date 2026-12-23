# frozen_string_literal: true

require_relative 'test_helper'

class SelectorTest < RepoTest
  def test_repeated_edits_by_one_cop_can_switch_between_ast_and_bytecode
    # Prism compares signed zeros as equal, while the VM retains the sign bit.
    first = "if active?\n  run\nend\np +0.0\n"
    second = first.sub('+0.0', '-0.0')
    third = second.sub("if active?\n  run\nend", 'run if active?')
    fourth = third.sub('-0.0', '+0.0')
    edits = { first => second, second => third, third => fourth }
    inspector = Object.new
    inspector.define_singleton_method(:propose) do |_path, text, _cop|
      candidate = edits[text]
      Queneau::Inspector::Batch.new(candidate || text, candidate ? 1 : 0, false, nil)
    end

    assert_equal 'ISeq', Queneau::Verifier.new(first, 'f.rb').difference(third)
    selector = Queneau::Selector.new(inspector, 8)
    Queneau::VerificationPool.open(2) do |pool|
      results = pool.map(%w[a.rb b.rb]) { |path, w| selector.select(path, first, 'Test/Repeat', worker: w) }
      results.each do |result|
        assert_equal [first, second, third, fourth], result.versions
        assert_equal 'prism_ast', result.matched_by
        assert_equal 3, result.attempts
      end
    end
  end

  def test_node_ids_can_hold_back_an_otherwise_matching_unsafe_edit
    yes = "if a and b\n  p 1\nend\n"
    no = "if x = a and b\n  p 1\nend\n"
    project({ 'sample.rb' => yes }) do
      inspector = Queneau::Inspector.new([])
      selector = Queneau::Selector.new(inspector, 32, compare_node_ids: true)
      good = selector.select('sample.rb', yes, 'Style/AndOr')
      assert good.unsafe
      assert_equal 'matched', good.status
      assert_equal yes.sub('and', '&&'), good.text
      held = selector.select('sample.rb', no, 'Style/AndOr')
      assert held.unsafe
      assert_equal 'held', held.status
      assert_equal 'ISeq', held.reason
      assert_nil held.text
      result = Queneau::Selector.new(inspector, 32).select('sample.rb', no, 'Style/AndOr')
      assert_equal 'matched', result.status
      assert_equal no.sub('x = a and', '(x = a) &&'), result.text
      assert_equal yes, File.read('sample.rb')
    end
  end

  def test_agrees_with_autocorrect_all_and_differs_from_safe_mode
    src = "if a and b\n  p 1\nend\n"
    project({ 'sample.rb' => src }) do
      correction = Queneau::Inspector.new([]).propose('sample.rb', src, 'Style/AndOr')
      results = %w[-a -A].map do |flag|
        out, err, status = Open3.capture3(RbConfig.ruby, Gem.bin_path('rubocop', 'rubocop'),
                                          flag, '--only', 'Style/AndOr', '--stdin', 'sample.rb',
                                          '--stderr', stdin_data: src)
        assert_includes [0, 1], status.exitstatus, err
        out
      end
      assert_equal [src, correction.text], results
      refute_equal src, correction.text
    end
  end

  def test_reparse_after_partial_correction
    src = "if a and b\n  p 1\nend\nif c and d\n  p 2\nend\nif x = a and b\n  p 3\nend\n"
    project({ 'f.rb' => src }) do
      selector = Queneau::Selector.new(Queneau::Inspector.new([]), 32, compare_node_ids: true)
      result = selector.select('f.rb', src, 'Style/AndOr')
      assert_equal 'partial', result.status
      assert_equal src.sub('a and b', 'a && b').sub('c and d', 'c && d'), result.text
      assert_equal 1, result.pending
      assert_equal 'ISeq', result.reason
      assert_equal src, File.read('f.rb')
    end
  end

  def test_rejects_a_cycle_inside_one_cop
    inspector = Object.new
    def inspector.propose(_path, text, _cop)
      next_text = text.include?('"') ? "p 'x'" : 'p "x"'
      Queneau::Inspector::Batch.new(next_text, 1, false, nil)
    end
    selector = Queneau::Selector.new(inspector, 8)
    err = assert_raises(Queneau::Error) { selector.select('f.rb', 'p "x"', 'Example/Loop') }
    assert_match(/cycle/, err.message)
  end

  def test_hash_syntax_can_break_a_prism_consumer_even_with_identical_bytecode
    src = <<~RUBY
      def defaults
        { :limit => 10 }
      end
      entry = Ruby::Prism.find(method(:defaults)).body.body.first.elements.first
      puts entry.operator.length
    RUBY
    project({ 'example.rb' => src }) do
      selector = Queneau::Selector.new(Queneau::Inspector.new([]), 32)
      result = selector.select('example.rb', src, 'Style/HashSyntax')
      assert_equal src.sub(':limit =>', 'limit:'), result.text
      verifier = Queneau::Verifier.new(src, 'example.rb', sources: %w[ast], parsers: %w[prism])
      assert_equal 'AST', verifier.difference(result.text)
      # In this example even the original line and column metadata match.
      images = [src, result.text].map do |source|
        bytes = RubyVM::InstructionSequence.compile(source, 'example.rb', 'example.rb', 1).to_binary
        [bytes.byteslice(0, 36), bytes.byteslice(44..)] # Exclude only source_hash.
      end
      assert_equal images.first, images.last
      out, err, status = Open3.capture3(RbConfig.ruby, 'example.rb')
      assert status.success?, err
      assert_equal "2\n", out
      File.write('example.rb', result.text)
      _, err, status = Open3.capture3(RbConfig.ruby, 'example.rb')
      refute status.success?
      assert_includes err, 'NoMethodError'
    end
  end
end
