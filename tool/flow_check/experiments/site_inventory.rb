# frozen_string_literal: true

require_relative '../../../lib/queneau'

# Measure the proof obligations of a single --lean --commit=all snapshot.
# Recheck both Git trees under explicitly supplied assumptions. No sources
# from the measured repository are executed or used as configuration.
class SiteInventory
  ROOT = File.expand_path('..', __dir__).freeze
  CHECKER = File.join(ROOT, '.lake/build/bin/flow-check').freeze
  # A sequence of predicates can use one postcondition on the
  # previous call or a receiver replay. Reject unknown bit patterns.
  NEGATION, NIL_TEST, RETURN, REPLAY = Queneau::Lean::Assumptions::MODES.fetch_values(
    'boolean-negation', 'nil-comparison', 'returns', 'repeated-read'
  )
  PREDICATES = [NEGATION, NIL_TEST, NEGATION | NIL_TEST].product([RETURN, REPLAY])
                                                        .to_h { |ops, input| [ops | input, 'combined'] }.freeze
  ORDER_TEST = Queneau::Lean::Assumptions::MODES.fetch_values('integer-order', 'numeric-predicates').reduce(:|)
  KINDS = Queneau::Lean::Checker::KINDS.merge(PREDICATES).merge(
    0 => 'conditional-paths', (NEGATION | NIL_TEST) => 'combined', ORDER_TEST => 'combined'
  ).freeze
  SITE_MODES = (Queneau::Lean::Checker::KINDS.keys - [4, 8, 16, 32, Queneau::Lean::Assumptions::SYNC_YIELD,
                                                      Queneau::Lean::Assumptions::PRESERVED_STACK,
                                                      Queneau::Lean::Checker::YIELD_GUARDS]).freeze

  def initialize(repo, assumptions, sources: nil)
    @repo = Queneau::Repository.new(repo)
    @tip = @repo.resolve('HEAD')
    @base = @repo.parent(@tip)
    @options = Queneau::ComparisonOptions.new
    parser = OptionParser.new
    @options.register(parser)
    args = ['--lean', "--assume=#{assumptions}"]
    args << "--sources=#{sources}" if sources
    parser.parse!(args)
  end

  def run(require_entries: false)
    files = {}
    policy = @options.policy
    Queneau::VerificationPool.open(1, lean: CHECKER, assume: @options.assume) do |pool|
      @repo.verify_trees(@base, @tip, pool: pool, **policy) do |path, match|
        files[path] = { matched_by: match }
      end
    end
    self.class.inspect_pairs(@options.assume) do |batch|
      files.each do |path, row|
        batch.add(path, row) { |side| @repo.git('cat-file', 'blob', "#{side.zero? ? @base : @tip}:#{path}") }
      end
    end
    check_entries!(files) if require_entries
    { before: @repo.tree(@base), after: @repo.tree(@tip), assume: @options.assume, files: files }
  end

  def check_entries!(files)
    missing = files.reject { |_, row| row[:matched_by] == 'prism_iseq' || row[:file_entry] }
    raise "incomplete entry analysis: #{missing.keys.join(', ')}" unless missing.empty?
  end
  private :check_entries!

  # The development replay and the Git audit must use the same
  # compiler options and decoder. Keep the original virtual path for
  # __FILE__ and metadata even when the pairs have no repository.
  def self.inspect_pairs(assume, operands: false)
    Dir.mktmpdir('site-inventory') do |dir|
      batch = Pairs.new(dir, operands ? ['--operands', *assume] : assume)
      yield batch
      batch.finish!
    end
  end

  # Match each Lean response to its input in request order.
  class Pairs
    def initialize(dir, assume)
      @dir = dir
      @assume = assume
      @rows = []
      @lines = []
    end

    def add(path, row)
      mode = KINDS.key(row.fetch(:matched_by).delete_prefix('prism_').tr('_', '-'))
      return unless SITE_MODES.include?(mode)

      names = 2.times.map do |side|
        image = Queneau::Lean::Binary.compile(yield(side), path, specialized_instruction: false)
        name = "#{@rows.size}-#{side}.#{image.stamp}"
        File.binwrite(File.join(@dir, name), image.bytes)
        name
      end
      @lines << [mode, *names].join(' ')
      @rows << row
    end

    def finish!
      return if @rows.empty?

      File.write(File.join(@dir, 'pairs'), "#{@lines.join("\n")}\n")
      output, status = Open3.capture2('lake', '-q', 'exe', 'site-inventory', @dir, *@assume, chdir: ROOT)
      raise "inventory failed: #{output}" unless status.success?

      results = output.lines.map { |line| decode(line) }
      raise 'incomplete inventory' unless results.size == @rows.size

      @rows.zip(results) { |row, result| row.merge!(result) }
    end

    private

    def decode(line)
      row = JSON.parse(line, symbolize_names: true)
      row.fetch(:bodies).each do |body|
        body.fetch(:rules).map! { |id| KINDS.fetch(id) }
        body.fetch(:on_each_visit).each_with_index do |entry, i|
          entry[:rule] = KINDS.fetch(entry.fetch(:rule))
          next unless entry[:rule] == 'conditional-paths' && entry[:subject] == 'stable-read'

          # The dispatch family is shared with replay. A moved read
          # has a different premise, including when entry analysis fails.
          body.fetch(:rules)[i] = entry[:rule] = 'stable-read'
        end
      end
      row
    end
  end
end

if $PROGRAM_NAME == __FILE__
  require_entries = false
  sources = nil
  parser = OptionParser.new do |opts|
    opts.banner = 'Usage: ruby site_inventory.rb [--require-entries] [--sources=LIST] REPOSITORY ASSUMPTIONS'
    opts.on('--sources=LIST', 'Use the same comparison sources as --commit=all') { |list| sources = list }
    opts.on('--require-entries', 'Require entry conditions for every file outside ISeq equality') do
      require_entries = true
    end
  end
  parser.parse!
  abort parser.to_s unless ARGV.size == 2
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  puts JSON.generate(SiteInventory.new(*ARGV, sources: sources).run(require_entries: require_entries))
end
