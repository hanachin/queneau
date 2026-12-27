# frozen_string_literal: true

require 'json'
require 'prism'
require_relative 'iseq_projection'

module CopAudit
  # Diagnostic projection of MRI 4.1's to_a, never an equivalence check.
  # Keep the original instruction order, including labels and trace events.
  class RaiseArgs
    include ISeqProjection

    RAISE_ONE = [:send, { mid: :raise, flag: 20, orig_argc: 1 }.freeze, nil].freeze

    def self.analyze(row)
      source, corrected = row.fetch(:versions)
      old, replacement = row[:versions].map { |text| invocation(text, row.fetch(:line)) }
      klass, args = check_calls(old, replacement)
      patched = source.dup.bytesplice(old.start_offset...old.end_offset, replacement.slice)
      raise 'other edits' unless patched == corrected

      projection = new(row.fetch(:path), args.size)
      { exception: klass.slice, argc: args.size, projected: projection.match?(source, corrected) }
    end

    def self.check_calls(old, replacement)
      raise 'unexpected raise' unless old.arguments.arguments.one?

      constructor = old.arguments.arguments.fetch(0)
      klass = constructor.receiver
      args = constructor.arguments&.arguments || []
      raise 'unexpected constructor' unless ordinary_new?(constructor, klass, args)
      raise 'unexpected arguments' unless replacement.arguments.arguments.map(&:slice) == [klass, *args].map(&:slice)

      [klass, args]
    end

    def self.invocation(text, line)
      calls = Prism.parse(text).value.find_all do |node|
        node.type == :call_node && node.name == :raise && node.start_line == line && !node.receiver && !node.block
      end
      raise 'ambiguous raise' unless calls.one?

      calls.first
    end

    def self.ordinary_new?(call, klass, args)
      call.name == :new && !call.block && !call.safe_navigation? &&
        %i[constant_read_node constant_path_node].include?(klass.type) && args.size <= 1 &&
        args.none? { |arg| %i[splat_node keyword_hash_node].include?(arg.type) }
    end

    def initialize(path, argc)
      @path = path
      @constructor = [:send, { mid: :new, flag: 16, orig_argc: argc }, nil]
      @replacement = [:send, { mid: :raise, flag: 20, orig_argc: argc + 1 }, nil]
    end

    def match?(source, corrected)
      @changes = []
      left, right = [source, corrected].map do |text|
        raw = RubyVM::InstructionSequence.compile_prism(text, @path, @path, 1, specialized_instruction: false)
        project(raw.to_a, {})
      end
      align(left, right) && @changes.uniq.one?
    end

    private

    # A block body may appear twice, under both send and its catch entry.
    # Require all changed instruction streams to be the same pair.
    def align(left, right)
      return true if left == right
      return false unless left.is_a?(Array) && right.is_a?(Array)
      return collapse?(left, right) if left.size == right.size + 1

      left.size == right.size && left.each_index.all? { |i| align(left[i], right[i]) }
    end

    def collapse?(left, right)
      i = left.each_index.find { |j| left[j] != right[j] }
      return false unless i && left[i, 2] == [@constructor, RAISE_ONE] && right[i] == @replacement

      @changes << [left, right]
      left.drop(i + 2) == right.drop(i + 1)
    end
  end
end

if $PROGRAM_NAME == __FILE__
  ARGF.each_line do |line|
    row = JSON.parse(line, symbolize_names: true)
    next unless row[:cop] == 'Style/RaiseArgs'

    puts JSON.generate(row.slice(:path, :line).merge(CopAudit::RaiseArgs.analyze(row)))
  end
end
