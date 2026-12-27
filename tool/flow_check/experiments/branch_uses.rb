# frozen_string_literal: true

require_relative '../../cop_audit/assumptions'

# Inventory only. A target opcode is a clue to the next use of a value,
# never evidence that a rewrite is equivalent or that a path is reachable.
module BranchUses
  # Look up branch targets inside each ISeq, including nested bodies.
  class Sites
    attr_reader :targets, :calls

    def initialize(source)
      @targets = []
      @calls = Hash.new(0)
      visit(RubyVM::InstructionSequence.compile_prism(source, specialized_instruction: false))
    end

    def visit(iseq)
      body = iseq.to_a.fetch(13)
      labels = {}
      following = nil
      body.reverse_each do |op|
        labels[op] = following if op.is_a?(Symbol)
        next unless op.is_a?(Array)

        following = op.first
        calls[op[1][:mid]] += 1 if following == :send
      end
      body.grep(Array).each { |op, dest| targets << labels.fetch(dest) if op == :branchnil }
      iseq.each_child { |child| visit(child) }
    end
  end

  def self.compare(versions)
    before, after = versions.map { |source| Sites.new(source) }
    fewer = %i[nil? !].select { |name| before.calls[name] > after.calls[name] }
    { before: before.targets, after: after.targets, fewer: fewer }
  rescue SyntaxError, ArgumentError => e
    { error: e.message }
  end

  def self.report(files, output)
    replay = CopAudit::ModePairs.new('example.rb')
    files.each do |file|
      File.foreach(file) do |line|
        row = replay.replay(JSON.parse(line, symbolize_names: true))
        next unless row

        result = row.slice(:id, :cop, :error, :unsupported)
        %i[safe_mode all_mode].each do |mode|
          result[mode] = compare(row[mode]) if row[mode]
        end
        output.puts JSON.generate(result)
      end
    end
  end
end

BranchUses.report(ARGV, $stdout) if $PROGRAM_NAME == __FILE__
