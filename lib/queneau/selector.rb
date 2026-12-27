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
      start = 0
      unsafe = false
      matched_by = nil
      loop do
        batch = @inspector.propose(path, versions.last, cop)
        unsafe ||= batch.unsafe
        verifier = worker.verifier(versions.last, path, **@verification) if batch.pending.positive?
        picked, comparison, start = pick(batch, verifier, start) do |candidate|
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

    def pick(batch, verifier, start)
      rejection = nil
      candidates(batch, start) do |candidate, index|
        yield candidate
        comparison = verifier.compare(candidate)
        return [candidate, comparison, index] unless comparison.reason

        rejection ||= comparison
      end
      [nil, rejection]
    end

    # Always try the whole batch. After an individual edit, resume at its
    # ordinal in the fresh list, wrapping around to revisit earlier rejects.
    # No ranges or previous verdicts survive a change of source.
    def candidates(batch, start)
      return if batch.pending.zero?

      yield batch.text, 0
      return if batch.pending == 1

      batch.pending.times do |step|
        index = (start + step) % batch.pending
        yield batch.rewrite.call(index), index
      end
    end
  end
end
