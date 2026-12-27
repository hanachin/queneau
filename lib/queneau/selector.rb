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
      propose = ->(text) { @inspector.propose(path, text, cop) }
      seen = Set[original]
      versions = [original]
      attempts = 0
      start = 0
      unsafe = false
      matched_by = nil
      loop do
        batch = propose.call(versions.last)
        verifier = prepare(worker, batch, versions.last, path)
        picked, comparison, start = pick(batch, verifier, start, seen, propose) do |candidate, risky|
          unsafe ||= risky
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

    def prepare(worker, batch, original, path)
      worker.verifier(original, path, **@verification) if batch.pending.positive?
    end

    def check_candidate!(candidate, seen, attempts, path, cop)
      raise Error, "#{path} #{cop} exceeded --max-attempts #{@max_attempts}" if attempts > @max_attempts
      raise Error, "#{path} #{cop} correction cycle" if seen.include?(candidate)
    end

    def pick(batch, verifier, start, seen, propose)
      rejection = nil
      candidates(batch, start) do |candidate, index|
        yield candidate, batch.unsafe
        comparison = verifier.compare(candidate)
        return [candidate, comparison, index] unless comparison.reason

        rejection ||= comparison
      end
      if comparable?(rejection)
        follow(propose, batch, seen) do |proposal|
          yield proposal.text, proposal.unsafe
          comparison = verifier.compare(proposal.text)
          return [proposal.text, comparison, 0] unless comparison.reason

          break unless comparable?(comparison)
        end
      end
      [nil, rejection]
    end

    def comparable?(comparison)
      %w[ISeq AST flow guards].include?(comparison&.reason)
    end

    # One pass may leave a partially rewritten expression. Only after all
    # immediate edits fail can the inspector discard its original ranges.
    # Keep the same verifier until it accepts a complete proposal.
    def follow(propose, batch, seen)
      tried = Set[batch.text]
      loop do
        batch = next_batch(propose, batch.text)
        break unless batch
        break if batch.pending.zero? || seen.include?(batch.text) || !tried.add?(batch.text)

        yield batch
      end
    end

    def next_batch(propose, text)
      propose.call(text)
    rescue Unsupported
      # RuboCop may be unable to parse a proposal accepted by MRI's parser.
      nil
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
