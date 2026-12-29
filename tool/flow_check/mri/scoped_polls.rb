# frozen_string_literal: true

# Changing a branch in one method must not hide a poll in another.
# The injected interrupt is synthetic. Use only these fixed definitions.
class ScopedPolls
  PATH = '<queneau-vm-test>'
  RULES = %w[numeric-predicates non-false:local:x unobserved-branch-polls].freeze
  SOURCE = <<~CODE
    class ScopedPolls
      def project(x)
        x.run if x
      end

      def check(xs)
        n = xs.length
        ready? || other
        n == 0
      end

      def entry(x, xs)
        result = project(x)
        [result, check(xs)]
      rescue Repeat
        record(:retry)
        retry
      ensure
        record(:ensure)
      end
    end
  CODE
  FINAL = SOURCE.sub('x.run if x', 'x&.run').sub('n == 0', 'n.zero?').freeze
  CASES = %i[normal absent retry fail].freeze
  class Repeat < StandardError; end

  def record(event)
    @effects << event
  end

  def ready?
    record(:ready)
    true
  end

  def run
    record(:run)
    :ok
  end

  def length
    @count += 1
    record(@count)
    raise Repeat if @kind == :retry && @count == 1
    raise ArgumentError if @kind == :fail
    return nil if @kind == :invalid

    0
  end

  def call(kind)
    @effects = []
    @count = 0
    @kind = kind
    x = { absent: nil, bad: false }.fetch(kind, self)
    [entry(x, self), @effects]
  rescue Interrupt, StandardError => e
    [e.class.name, @effects]
  end

  def self.samples(dir)
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    [SOURCE, FINAL].each_with_index do |text, side|
      image = RubyVM::InstructionSequence.compile_prism(text, PATH, PATH, 1, options)
      path = File.join(dir, "#{side}.#{image.source_hash}")
      File.binwrite(path, image.to_binary)
      puts path
      image.eval
      [*CASES, :invalid, :bad].each do |kind|
        warn "S #{side} #{kind}"
        warn "R #{new.call(kind).inspect}"
      end
    end
  end

  def self.collect(ruby, inject, specialized)
    env = BranchSamples.environment(inject, specialized: specialized, nested: true)
    Dir.mktmpdir do |dir|
      files, log, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples', dir)
      abort log unless status.success?

      key = nil
      rows = log.each_line(chomp: true).with_object({}) do |line, data|
        if line =~ /\AS (\d) (\w+)\z/
          key = [Regexp.last_match(1).to_i, Regexp.last_match(2).to_sym]
          data[key] = []
        elsif key
          data.fetch(key) << line
        end
      end
      verify(files.lines(chomp: true), rows) if inject.zero? && !specialized
      rows
    end
  end

  def self.verify(files, rows)
    answer = NumberInputs.inspect_pair(files, RULES, mode: 4096)
    sites = answer.fetch('sites')
    mask = sites.first.fetch('branch_polls')
    abort answer.inspect unless answer.fetch('changed') == 2 && sites.map { |r| r.fetch('record') } == [2, 2, 2, 3]

    read = sites.last.dig('assigned_number', 'read_pc')
    %w[before after].each_with_index do |side, index|
      trace = rows.fetch([index, :absent])
      verify_mask(mask, trace, side)
      abort 'changed numeric read' unless trace.include?("I #{read.fetch(index)} getlocal_WC_0")
      abort 'missing visible poll' unless trace.fetch(trace.index('Q t') - 1).end_with?('branchif t')
    end
  end

  def self.verify_mask(mask, trace, side)
    poll = trace.fetch(trace.index(side == 'before' ? 'Q n' : 'Q n n') - 1).split
    abort poll.inspect unless poll[2] == (side == 'before' ? 'branchunless' : 'branchnil')
    abort mask.inspect unless [poll[1].to_i] == mask.fetch(side) && mask.fetch("quiet_#{side}") == mask.fetch(side)
  end

  def self.observe(rows, kind, side)
    trace = rows.fetch([side, kind]).grep(/\A[BHKPQR]( |\z)/)
    # Only these two entries correspond to the marked test. Its
    # pre-pop stack contains a duplicate nil in the second image.
    if kind == :absent
      expected = side.zero? ? 'Q n' : 'Q n n'
      abort trace.inspect unless trace.first(2) == [expected, 'B']

      trace.shift(2)
    end
    trace
  end

  def self.control(rows)
    before, after = [0, 1].map { |side| rows.fetch([side, :invalid]).last }
    abort before unless before == 'R [[:ok, false], [:run, 1, :ready, :ensure]]'
    abort after unless after == 'R ["NoMethodError", [:run, 1, :ready, :ensure]]'
    before, after = [0, 1].map { |side| rows.fetch([side, :bad]).last }
    abort before unless before == 'R [[nil, true], [1, :ready, :ensure]]'
    abort after unless after == 'R ["NoMethodError", [:ensure]]'
  end

  def self.compare(rows, kind)
    left, right = [0, 1].map { |side| observe(rows, kind, side) }
    abort "#{kind}: #{left} #{right}" unless left == right && left.last.start_with?('R ')
    expected = kind == :fail ? [] : ['Q t']
    abort "numeric poll: #{left}" unless left.grep(/\AQ /) == expected
  end

  def self.check(ruby)
    [0, 1].product([false, true]).sum do |inject, specialized|
      rows = collect(ruby, inject, specialized)
      control(rows) if inject.zero?
      # An interrupt *at* the projected branch is outside the premise.
      # Do not count it as evidence for or against this conditional law.
      valid = inject.zero? ? CASES : CASES - [:absent]
      valid.each { |kind| compare(rows, kind) }
      expected = inject.zero? ? '[:ok, true]' : '"Interrupt"'
      effects = '[:run, 1, :retry, :run, 2, :ready, :ensure]'
      abort 'lost retry or interrupt' unless rows.fetch([0, :retry]).last == "R [#{expected}, #{effects}]"
      valid.size
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV.first == '--samples'
  ScopedPolls.samples(ARGV.fetch(1))
elsif $PROGRAM_NAME == __FILE__
  require_relative 'number_inputs'
  require_relative 'branch_samples'
  puts "#{ScopedPolls.check(ARGV.fetch(0))} paired runs with an unprojected numeric method"
end
