# frozen_string_literal: true

require_relative 'evidence'

module CopAudit
  # Experiments are confined to the tool. Each comparison still goes through
  # Verifier, including __LINE__ normalization and the ordinary syntax checks.
  class CompileVariant < Queneau::Verifier
    OPTIONS = %i[inline_const_cache peephole_optimization tailcall_optimization specialized_instruction
                 operands_unification instructions_unification].to_h { |key| [key, false] }.freeze

    def initialize(original, path, compiler_options: OPTIONS, **)
      @compiler_options = compiler_options
      super(original, path, **)
    end

    private

    def capture(text, parser)
      iseq = RubyVM::InstructionSequence.public_send(:"compile_#{parser}", text, @path, @path, 1, @compiler_options)
      Queneau::Bytecode.payload(iseq.to_binary, iseq.source_hash, **@bytecode_options)
    end
  end

  # Count comment-only blockers without changing any user-visible policy.
  class WithoutComments < Queneau::Verifier
    private

    def comments(_parsed)
      []
    end
  end

  # Exercise each independent CLI check against the same pair of revisions.
  class Matrix
    CHECKS = {
      'ast' => { sources: %w[ast] }, 'iseq' => { sources: %w[iseq] },
      'prism_ast' => { sources: %w[ast], parsers: %w[prism] },
      'parsey_ast' => { sources: %w[ast], parsers: %w[parse.y] },
      'prism_iseq' => { sources: %w[iseq], parsers: %w[prism] },
      'parsey_iseq' => { sources: %w[iseq], parsers: %w[parse.y] }
    }.merge(
      Queneau::ComparisonOptions::CHECKS.to_h { |check| [check, { "compare_#{check.tr('-', '_')}": true }] }
    ).freeze

    def initialize(original, path)
      @original = original
      @path = path
      @verifiers = {}
    end

    def analyze(candidate)
      result = verifier.compare(candidate)
      if result.matched_by
        blocked = CHECKS.filter_map { |name, opts| name if verifier(**opts).difference(candidate) }
        return { status: 'accepted', match: result.matched_by, blocked: blocked }
      end

      case result.reason
      when 'comments'
        match = verifier(WithoutComments).compare(candidate).matched_by
        { status: 'held', reason: 'comments', without_comments: match }
      when 'ISeq'
        alternatives(candidate)
      else
        { status: 'unsupported', reason: result.reason }
      end
    rescue Queneau::Unsupported => e
      { status: 'unsupported', reason: e.message }
    end

    def chain(versions)
      return if versions.size == 2

      versions.each_cons(2).map do |before, after|
        result = Queneau::Verifier.new(before, @path).compare(after)
        result.matched_by || result.reason
      rescue Queneau::Unsupported => e
        e.message
      end
    end

    private

    def verifier(klass = Queneau::Verifier, **options)
      @verifiers[[klass, options]] ||= klass.new(@original, @path, **options)
    end

    def alternatives(candidate)
      vcall = verifier(compare_vcall: false).compare(candidate).matched_by
      unoptimized = verifier(CompileVariant, sources: %w[iseq]).compare(candidate).matched_by
      @evidence ||= Evidence.new(@original, @path)
      { status: 'held', reason: 'ISeq', vcall: vcall, unoptimized: unoptimized,
        **@evidence.compare(candidate) }
    end
  end
end
