# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/flow_audit'

class BisimulationTest < Minitest::Test
  Flow = CopAudit::ControlFlow
  Bisim = CopAudit::Bisimulation

  def test_backward_jumps_match_mri_labels_and_close_the_loop
    left = "begin\n  top\nend while [1]\n"
    right = "begin\n  top\nend while true\n"
    graphs = decode(left, right)
    graphs.fetch(0).zip([left, right]).each do |graph, source|
      instructions = RubyVM::InstructionSequence.compile_prism(source).to_a.last.grep(Array)
      jumps = instructions.filter_map { |name, target| target if name == :jump }
      actual = graph.values.filter_map { |label, edges| :"label_#{edges.first}" if label.first == 'jump' }
      assert_equal jumps, actual
    end
    result = audit(left, right)
    assert_equal :unsupported, result[:stopped_at]
    assert_equal :strong, result.dig(:bisimulation, :mode)
    assert_equal :strong, audit(right, left).dig(:bisimulation, :mode)
  end

  def test_a_many_to_one_relation_on_both_arms_inside_a_loop
    left = 'def f; while a; if b; note(1); else; note(0); note(1); end; end; end'
    right = 'def f; while a; unless b; note(0); end; note(1); end; end'
    graphs = decode(left, right)
    result = audit(left, right).fetch(:bisimulation)
    assert_equal :weak, result[:mode]
    assert_equal :weak, audit(right, left).dig(:bisimulation, :mode)

    proof = JSON.parse(JSON.generate(result[:proof]))
    assert Bisim.valid?(graphs, :weak, proof)
    refute Bisim.valid?(graphs, :strong, proof)
    index, pairs = proof.fetch(0)
    assert_operator pairs.map(&:last).uniq.size, :<, pairs.size
    pairs.each do |pair|
      refute Bisim.valid?(graphs, :weak, [[index, pairs - [pair]]])
    end

    wrong = right.sub('unless', 'if')
    refute Bisim.valid?(decode(left, wrong), :weak, proof)
    assert_equal :graph, audit(left, wrong).dig(:bisimulation, :stopped_at)
  end

  def test_proof_must_cover_every_changed_method
    left = 'def f; return 1; end; def g; return 2; end'
    right = left.gsub('return ', '')
    graphs = decode(left, right)
    proof = audit(left, right).dig(:bisimulation, :proof)
    assert_equal 2, proof.size
    assert Bisim.valid?(graphs, :strong, proof)
    refute Bisim.valid?(graphs, :strong, proof.drop(1))
    refute Bisim.valid?(graphs, :strong, [proof.first, proof.first])
    refute Bisim.valid?(graphs, :strong, [[proof.first.first, [[0, 0], [999, 999]]], proof.last])
  end

  def test_silent_cycles_cannot_prove_termination_or_hide_a_call
    loop_graph = { 0 => [['jump', 0], [2]], 2 => [['jump', 0], [0]] }
    finish = { 0 => [['leave', 0], []] }
    [loop_graph, finish].each do |graph|
      assert_nil Bisim::Weak.new(loop_graph, graph).relation
      refute Bisim::Weak.new(loop_graph, graph).valid?([[0, 0]])
    end
    assert_equal :graph, audit('while a; work; end', 'until a; work; end').dig(:bisimulation, :stopped_at)
    assert_equal :graph, audit('while true; work; end', 'work').dig(:bisimulation, :stopped_at)
  end

  def test_events_and_call_operands_are_observable
    finish = { 0 => [['leave', 0], []] }
    jump = { 0 => [['jump', 8], [2]], 2 => [['leave', 0], []] }
    refute Bisim::Weak.new(jump, finish).valid?([[0, 0]])
    assert_equal :graph, audit('while a; work; end', 'while a; work(); end').dig(:bisimulation, :stopped_at)
    assert_equal :graph, audit('while a; work(1); end', 'while a; work(0); end').dig(:bisimulation, :stopped_at)
  end

  def test_preconditions_and_stateful_sites
    assert_equal({ baseline: 'comments' }, audit('x', 'x # added'))
    left = <<~'RUBY'
      def f(a); if a; s = "a"; /#{s}/o; else; s = "b"; /#{s}/o; end; end
    RUBY
    right = <<~'RUBY'
      def f(a); if a; s = "a"; else; s = "b"; end; /#{s}/o; end
    RUBY
    assert audit(left, right).fetch(:bisimulation).key?(:stopped_at)
    ['def f(a = x); return a; end', 'def f; return x; rescue; nil; end'].each do |source|
      assert_equal :unsupported, audit(source, source.sub('return ', '')).dig(:bisimulation, :stopped_at)
    end
  end

  private

  def decode(left, right)
    images = [left, right].map { |s| Flow.capture(s, 'sample.rb') }
    Flow.decode(*images, cycles: true)
  end

  def audit(left, right)
    CopAudit::FlowAudit.new(bisimulation: true).compare(left, right, 'sample.rb')
  end
end
