# frozen_string_literal: true

require 'digest/sha2'
require_relative 'lean/report'

module Queneau
  # Describe a completed comparison, without retaining source text or
  # changing a decision. Recording runs on the coordinator, in input order.
  class Explanation
    # Failed checks must never emit a successful history record.
    class Rejected < Error
      attr_reader :row

      def initialize(message, **row)
        super(message)
        @row = { event: 'verification_failed', **row }
      end
    end

    def self.fields(steps)
      steps ? { explanation: steps } : {}
    end

    def self.skipped(reason)
      [{ status: 'skipped', reason: reason, proof: { kind: 'input' } }]
    end

    def initialize(binary = nil, assume = [])
      @verified = {}
      @lean = Lean::Report.new(binary, assume) if binary
    end

    def close
      @lean&.close
    end

    def step(path, before, after, result)
      inputs = Lean::Inputs.identify(path, before, after)
      verdict = if result.reason
                  { status: 'held', reason: result.reason }
                else
                  { status: 'matched', matched_by: result.matched_by }
                end
      proof = if result.evidence && @lean
                @lean.describe(inputs, result.evidence, before, after)
              else
                explain(result)
              end
      { **verdict, before: inputs.before, after: inputs.after, proof: proof }
    end

    # Verification may cover a whole batch or a later commit boundary.
    # A direct check replaces intermediate proofs for that particular path.
    def verification(path)
      steps = @verified[path] = []
      lambda do |before, after, result|
        steps << step(path, before, after, result)
        next unless result.reason

        reason = "verification failed for #{path}: #{result.reason}"
        raise Rejected.new(reason, explanation: { path => steps })
      end
    end

    def take
      rows = @verified.sort.to_h
      @verified.clear
      { explanation: rows }
    end

    private

    def explain(result)
      return { kind: 'comparison' } if result.reason && %w[ISeq AST flow guards].include?(result.reason)
      return { kind: 'input' } if result.reason

      parser, source = result.matched_by.split('_', 2)
      parser = 'parse.y' if parser == 'parsey'
      { kind: 'comparison', engine: 'ruby', parser: parser, source: source }
    end
  end
end
