# frozen_string_literal: true

require_relative '../../lib/queneau'

module CopAudit
  # Diagnostic projections only. ISeq#to_a loses information, so none of
  # these comparisons can cause a candidate to pass Queneau's verifier.
  class Evidence
    ORDER = %i[globals methods arguments call_flags definitions parameters slots locals
               handlers constants opcodes operands].freeze

    def initialize(source, path)
      @path = path
      @source = source
    end

    def compare(candidate)
      @original ||= project(@source)
      current = project(candidate)
      changed = ORDER.reject { |key| @original[key] == current[key] }
      changed = hidden_differences(candidate) if changed.empty?
      { differences: changed, desugared: desugared?(candidate) }
    rescue SyntaxError
      { differences: [:compilation], desugared: false }
    end

    private

    # ISeq#to_a does not expose anonymous forwarding or reassignment
    # state. Read the same validated IBF records used in the actual decision.
    def hidden_differences(candidate)
      first, last = [@source, candidate].map { |text| hidden_fields(text) }
      first.keys.reject { |key| first[key] == last[key] }
    end

    def hidden_fields(source)
      records, = Queneau::Bytecode.capture(source, @path)
      flags = records.map { |record| record.dig(0, 1, 0) }
      { anonymous_rest: flags.map { |flag| flag.anybits?(1 << 10) },
        anonymous_kwrest: flags.map { |flag| flag.anybits?(1 << 11) },
        local_states: records.map { |record| record.dig(4, 1) } }
    end

    def desugared?(candidate)
      @ast ||= desugar(@source)
      @ast === desugar(candidate) # rubocop:disable Style/CaseEquality
    end

    def desugar(source)
      Ruby::Prism::DesugarCompiler.new.visit(Queneau::Verifier.parse(source, @path).value)
    end

    def project(source)
      data = ORDER.to_h { |key| [key, []] }
      iseq = RubyVM::InstructionSequence.compile_prism(source, @path, @path, 1)
      visit(iseq.to_a, data)
      data
    end

    def visit(body, data)
      data[:definitions] << [body[5], body[9]]
      data[:parameters] << body[11]
      data[:slots] << body[10].size
      body[12].each do |kind, handler, *_|
        data[:handlers] << kind
        visit(handler, data) if handler
      end
      body[13].grep(Array).each { |insn| instruction(insn, data) }
    end

    def instruction(insn, data)
      opcode, *args = insn
      data[:opcodes] << opcode
      data[:globals] << insn if %i[getglobal setglobal getspecial setspecial].include?(opcode)
      data[:locals] << insn if opcode.to_s.match?(/\A(get|set)(local|blockparam)/)
      data[:constants] << insn if %i[getconstant setconstant opt_getconstant_path].include?(opcode)
      # Use the instruction's operand types, so that a literal hash or array
      # cannot be mistaken for call data or a nested ISeq.
      types = Queneau::Bytecode::Code::OPERANDS.fetch(opcode.to_s)
      raise Queneau::Error, "unexpected operand count: #{opcode}" unless types.size == args.size

      args.each_with_index { |arg, i| operand(types[i], arg, data) }
    end

    def operand(type, arg, data)
      if type == 'C' && arg
        data[:methods] << arg[:mid]
        data[:arguments] << [arg[:orig_argc], arg[:kw_arg]]
        data[:call_flags] << arg[:flag]
      elsif type == 'S'
        visit(arg, data) if arg
      else
        data[:operands] << arg
      end
    end
  end
end
