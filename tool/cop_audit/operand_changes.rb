# frozen_string_literal: true

require 'json'
require_relative 'iseq_projection'

module CopAudit
  # Count examples whose projected ISeq differs only at the expected operand.
  # This says nothing about what the receiver or the globals mean at runtime.
  class OperandChanges
    include ISeqProjection

    GROUPS = %w[program-name hash-key slice english].freeze
    ALIASES = { :$0 => :$PROGRAM_NAME, :$~ => :$LAST_MATCH_INFO, :$! => :$ERROR_INFO, :$> => :$DEFAULT_OUTPUT }.freeze

    def initialize(row)
      @group = row.fetch(:group)
      @code = row.fetch(:versions).map do |text|
        path = row.fetch(:path)
        project(RubyVM::InstructionSequence.compile_prism(text, path, path, 1, specialized_instruction: false).to_a, {})
      end
      @changes = []
    end

    def match?
      align(*@code) && @changes.uniq.one?
    end

    private

    def align(before, after)
      return true if before == after
      return false unless before.is_a?(Array) && after.is_a?(Array) && before.size == after.size

      before.each_index.all? do |index|
        next true if before[index] == after[index]
        next align(before[index], after[index]) unless substitution?(before, after, index)

        @changes << [before, after, index]
      end
    end

    def send_one(name)
      [:send, { mid: name, flag: 16, orig_argc: 1 }, nil]
    end

    def substitution?(before, after, index)
      case @group
      when 'slice'
        before[index] == [:putobject, -1] && after[index] == [:putnil] &&
          before[index + 1, 2] == [[:newrange, 0], send_one(:[])]
      when 'hash-key'
        before[index] == send_one(:has_key?) && after[index] == send_one(:key?)
      else
        return false unless before[index] in [:getglobal, Symbol => name]

        ALIASES.key?(name) && (name == :$0) == (@group == 'program-name') && after[index] == [:getglobal, ALIASES[name]]
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  ARGF.each_line do |line|
    row = JSON.parse(line, symbolize_names: true)
    next unless CopAudit::OperandChanges::GROUPS.include?(row[:group])

    puts JSON.generate(row.slice(:id, :path, :group).merge(projected: CopAudit::OperandChanges.new(row).match?))
  end
end
