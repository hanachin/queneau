# frozen_string_literal: true

require_relative 'nested'
require_relative 'yield_guard_fixtures'

# Pass the exact images executed by miniruby to the packaged checker.
# Independently compare the two observed MRI histories for each input.
class LiveYieldGuards < LiveNested
  FIXTURES = 'yield_guard_fixtures.rb'
  DRIVER = File.expand_path('../.lake/build/bin/flow-check', __dir__)
  INJECT = %w[none gate-1 gate-2 block-leave block-leave-2 block-pop method-leave method-pop].freeze
  FILES = YieldGuardFixtures::SHAPES.size * 2
  PER_RUN = (YieldGuardFixtures::TESTS.size * FILES) + 2

  def self.environment(injection)
    super.merge('QUENEAU_TEST_SECOND' => injection.end_with?('-2') ? '1' : nil)
  end

  def self.request(left, right)
    pair = [left, right].flat_map { |path| [File.size(path), File.extname(path).delete_prefix('.')] }
    images = File.binread(left) + File.binread(right)
    %w[non-false truthy].each_with_index.map do |kind, i|
      header = [i, 16_384, *pair, 'sync-yield:map', "yield-#{kind}:map:x"].join(' ')
      "#{header}\n".b + images
    end.join
  end

  def self.proofs(files)
    paths = files.lines(chomp: true)
    abort 'missing IBF' unless paths.size == FILES
    paths.each_slice(2) do |a, b|
      out, err, status = Open3.capture3(DRIVER, '--ibf', stdin_data: request(a, b), binmode: true)
      abort err unless status.success?

      weak = File.basename(a).start_with?('map-true-') ? 'yield-guards:1' : 'no'
      abort out unless out.lines.drop(1).map(&:chomp) == ["0:#{weak}", '1:yield-guards:1']
    end
  end

  def self.category(saved, test, _events)
    return 'chain nil' if saved == 'chain' && test == 'nil'

    super
  end

  def self.histories(trace, totals, injection)
    pairs = {}
    runs = trace.lines.map(&:split).slice_before { |row| row.first == 'A' }.to_a
    abort 'missing runs' unless runs.size == PER_RUN
    runs.each do |lines|
      abort 'incomplete trace' unless lines.first.first == 'A' && lines.last.first == 'R'

      record(totals, pairs, [*lines.first.drop(1), injection], HandlerHistory.history(lines))
    end
    abort 'unpaired traces' unless pairs.empty?
  end

  def self.verify(ruby, dir)
    totals = Hash.new { |h, k| h[k] = Hash.new(0) }
    INJECT.each do |injection|
      files, trace = capture(ruby, dir, injection)
      proofs(files)
      histories(trace, totals, injection)
      abort "missed #{injection}" unless injection == 'none' || trace.include?('R Interrupt')
    end
    check_controls(totals)
    totals.each { |key, row| puts "#{key} #{row}" }
  end

  def self.check_controls(totals)
    falsy = totals.fetch('false')
    check_inside(totals.fetch('within premises'))
    abort 'missing false counterexample' unless falsy[:result] < falsy[:pairs]
    direct = totals.fetch('direct nil')
    unless direct[:result] == direct[:pairs] && direct[:trace] < direct[:pairs]
      abort 'expected equal results with different stacks'
    end

    chain = totals.fetch('chain nil')
    abort 'expected different branch polls' unless chain[:result] < chain[:pairs]
  end

  def self.check_inside(inside)
    # Exclude false in all shapes and nil in two, include twice in one.
    expected = ((YieldGuardFixtures::TESTS.size - 1) * YieldGuardFixtures::SHAPES.size) - 1
    abort 'missing in-contract traces' unless inside[:trace] == expected * INJECT.size
  end
end

Dir.mktmpdir { |dir| LiveYieldGuards.verify(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
