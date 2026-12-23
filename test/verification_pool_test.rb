# frozen_string_literal: true

require_relative 'test_helper'

class VerificationPoolTest < Minitest::Test
  include WorkerChecks

  def test_workers_are_bounded_reused_and_keep_independent_originals
    assert_empty active_workers
    warning = Warning[:experimental]
    Queneau::VerificationPool.open(3) do |pool|
      assert_empty pool.map([]) { flunk }
      assert_empty active_workers
      pool.map([1, 2]) { |n, worker| worker.parse("p #{n}", 'f.rb') }
      first_workers = active_workers
      assert_equal 2, first_workers.size

      values = pool.map(1..7) do |n, worker|
        verifier = worker.verifier("p #{n}", 'f.rb')
        n.times { assert_equal 'ISeq', verifier.difference("p #{n + 1}") }
        assert_nil verifier.difference("p  #{n}")
        n
      end
      assert_equal (1..7).to_a, values
      assert_equal 3, active_workers.size
      assert_empty first_workers - active_workers
    end
    assert_empty active_workers
    assert_equal warning, Warning[:experimental]
  end

  def test_worker_errors_are_propagated_and_all_workers_are_joined
    assert_empty active_workers
    error = assert_raises(Queneau::Unsupported) do
      Queneau::VerificationPool.open(2) do |pool|
        pool.map(['def (', 'p 1']) { |text, w| w.verifier(text, 'f.rb') }
      end
    end
    assert_equal 'syntax error', error.message
    assert_empty active_workers
  end

  def test_single_job_stays_on_calling_ractor_and_fiber
    fiber = Fiber.current
    assert_empty active_workers
    Queneau::VerificationPool.open(1) do |pool|
      pool.map([1, 2]) do |n, worker|
        assert_instance_of Queneau::Verifier, worker.verifier("p #{n}", 'f.rb')
        assert_same fiber, Fiber.current
        assert_empty active_workers
      end
    end
  end
end
