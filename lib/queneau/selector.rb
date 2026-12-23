# frozen_string_literal: true

module Queneau
  # Select a deterministic subset of a single cop's proposed edits.
  class Selector
    Result = Data.define(:versions, :unsafe, :attempts, :pending, :reason, :matched_by) do
      def text
        versions.last if versions.size > 1
      end

      def status
        return text ? 'partial' : 'held' if pending.positive?

        text ? 'matched' : 'unchanged'
      end
    end

    def initialize(inspector, max_attempts, **verification)
      @inspector = inspector
      @max_attempts = max_attempts
      @verification = verification
    end

    # Rejected alternatives share a verifier. An accepted edit invalidates
    # both the source ranges and the reference for the next comparison.
    def select(path, original, cop, worker: VerificationPool::Local)
      seen = Set[original]
      versions = [original]
      attempts = 0
      unsafe = false
      matched_by = nil
      loop do
        batch = @inspector.propose(path, versions.last, cop)
        unsafe ||= batch.unsafe
        verifier = worker.verifier(versions.last, path, **@verification) if batch.pending.positive?
        picked, comparison = pick(batch, verifier) do |candidate|
          attempts += 1
          check_candidate!(candidate, seen, attempts, path, cop)
        end
        return Result.new(versions, unsafe, attempts, batch.pending, comparison&.reason, matched_by) unless picked

        matched_by = comparison.matched_by
        versions << picked
        seen << picked
      end
    end

    private

    def check_candidate!(candidate, seen, attempts, path, cop)
      raise Error, "#{path} #{cop} exceeded --max-attempts #{@max_attempts}" if attempts > @max_attempts
      raise Error, "#{path} #{cop} correction cycle" if seen.include?(candidate)
    end

    def pick(batch, verifier)
      rejection = nil
      candidates(batch).each do |candidate|
        yield candidate
        comparison = verifier.compare(candidate)
        return [candidate, comparison] unless comparison.reason

        rejection ||= comparison
      end
      [nil, rejection]
    end

    # Don't split a single offense's multi-range edit into arbitrary hunks.
    def candidates(batch)
      Enumerator.new do |out|
        next if batch.pending.zero?

        out << batch.text
        batch.pending.times { |i| out << batch.rewrite.call(i) } if batch.pending > 1
      end
    end
  end
end
