# frozen_string_literal: true

require_relative '../../../lib/queneau'

# Measure the proof obligations of a single --lean --commit=all snapshot.
# Recheck both Git trees under explicitly supplied assumptions. No sources
# from the measured repository are executed or used as configuration.
class SiteInventory
  ROOT = File.expand_path('..', __dir__).freeze
  CHECKER = File.join(ROOT, '.lake/build/bin/flow-check').freeze
  # A single predicate site can require either or both operations,
  # plus a postcondition on the preceding send.
  KINDS = Queneau::Lean::Checker::KINDS.merge(
    (32_768 | 65_536) => 'combined', (32 | 32_768) => 'combined',
    (32 | 65_536) => 'combined', (32 | 32_768 | 65_536) => 'combined'
  ).freeze
  SITE_MODES = [64, 128, 256, 512, 1024, 2048, 4096, 32_768, 65_536,
                131_072, 262_144, 524_288, 1_048_576, 2_097_152, 4_194_304, 8_388_608].freeze

  def initialize(repo, assumptions)
    @repo = Queneau::Repository.new(repo)
    @tip = @repo.resolve('HEAD')
    @base = @repo.parent(@tip)
    @options = Queneau::ComparisonOptions.new
    parser = OptionParser.new
    @options.register(parser)
    parser.parse(['--lean', "--assume=#{assumptions}"])
  end

  def run(require_entries: false)
    files = {}
    policy = @options.policy
    Queneau::VerificationPool.open(1, lean: CHECKER, assume: @options.assume) do |pool|
      @repo.verify_trees(@base, @tip, pool: pool, **policy) do |path, match|
        files[path] = { matched_by: match }
      end
    end
    Dir.mktmpdir('site-inventory') { |dir| describe(dir, files) }
    if require_entries
      missing = files.reject { |_, row| row[:matched_by] == 'prism_iseq' || row[:file_entry] }
      raise "incomplete entry analysis: #{missing.keys.join(', ')}" unless missing.empty?
    end
    { before: @repo.tree(@base), after: @repo.tree(@tip), assume: @options.assume, files: files }
  end

  private

  def describe(dir, files)
    pairs = []
    File.open(File.join(dir, 'pairs'), 'w') do |io|
      files.each do |path, row|
        mode = KINDS.key(row[:matched_by].delete_prefix('prism_').tr('_', '-'))
        next unless SITE_MODES.include?(mode)

        names = [@base, @tip].map.with_index { |rev, i| write(dir, rev, path, "#{pairs.size}-#{i}") }
        io.puts [mode, *names].join(' ')
        pairs << row
      end
    end
    results = replay(dir)
    raise 'incomplete inventory' unless results.size == pairs.size

    pairs.zip(results) { |row, result| row.merge!(result) }
  end

  def write(dir, rev, path, id)
    source = @repo.git('cat-file', 'blob', "#{rev}:#{path}")
    image = Queneau::Lean::Binary.compile(source, path, specialized_instruction: false)
    name = "#{id}.#{image.stamp}"
    File.binwrite(File.join(dir, name), image.bytes)
    name
  end

  def replay(dir)
    output, status = Open3.capture2('lake', 'env', 'lean', '--run', 'experiments/SiteInventory.lean',
                                    dir, *@options.assume, chdir: ROOT)
    raise "inventory failed: #{output}" unless status.success?

    output.lines.map do |line|
      row = JSON.parse(line, symbolize_names: true)
      row.fetch(:bodies).each do |body|
        body.fetch(:rules).map! { |id| KINDS.fetch(id) }
        body.fetch(:on_each_visit).each { |entry| entry[:rule] = KINDS.fetch(entry.fetch(:rule)) }
      end
      row
    end
  end
end

if $PROGRAM_NAME == __FILE__
  require_entries = false
  parser = OptionParser.new do |opts|
    opts.banner = 'Usage: ruby site_inventory.rb [--require-entries] REPOSITORY ASSUMPTIONS'
    opts.on('--require-entries', 'Require entry conditions for every file outside ISeq equality') do
      require_entries = true
    end
  end
  parser.parse!
  abort parser.to_s unless ARGV.size == 2
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  puts JSON.generate(SiteInventory.new(*ARGV).run(require_entries: require_entries))
end
