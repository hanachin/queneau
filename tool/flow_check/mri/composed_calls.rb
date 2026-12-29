# frozen_string_literal: true

# The caller is unchanged. It enters both changed methods, once with
# an optional argument, and may retry after the second numeric read.
# Only this fixed program runs on the instrumented VM.
class ComposedCalls
  PATH = '<queneau-vm-test>'
  SOURCE = <<~CODE
    class ComposedCalls
      def empty(xs)
        n = xs.length
        n == 0
      end

      def pair(xs, twice = true)
        a = empty(xs)
        b = empty(xs) if twice
        return a, b
      end

      def entry(xs, once)
        once ? pair(xs, false) : pair(xs)
      rescue Again
        record(:retry)
        retry
      ensure
        record(:ensure)
      end
    end
  CODE
  FINAL = SOURCE.sub('return a, b', '[a, b]').sub('n == 0', 'n.zero?').freeze
  # The comparison and its leave now touch inside empty. The return
  # in pair no longer contributes a second changed ISeq.
  ADJACENT = FINAL.sub('n.zero?', 'return n == 0').freeze
  CASES = %i[normal once retry failure].freeze
  POINTS = %w[normal first second method-leave outer-leave method-pop rescue-pop ensure-pop].freeze

  class Again < StandardError; end

  def record(event)
    @events << event
  end

  def length
    @n += 1
    record(@n)
    if @n == 2
      raise Again if @kind == :retry
      raise ArgumentError if @kind == :failure
      return nil if @kind == :invalid
    end
    (@n - 1) % 2
  end

  def run(kind)
    @kind = kind
    @n = 0
    @events = []
    [entry(self, kind == :once), @events]
  rescue Interrupt, StandardError => e
    [e.class.name, @events]
  end

  def self.samples(dir, adjacent)
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    [adjacent ? ADJACENT : SOURCE, FINAL].each_with_index do |text, side|
      image = RubyVM::InstructionSequence.compile_prism(text, PATH, PATH, 1, options)
      path = File.join(dir, "#{side}.#{image.source_hash}")
      File.binwrite(path, image.to_binary)
      puts path
      image.eval
      [*CASES, :invalid].each do |kind|
        warn "S #{side} #{kind}"
        warn "R #{new.run(kind).inspect}"
      end
    end
  end

  def self.collect(ruby, point, specialized, adjacent)
    n = { 'first' => 1, 'second' => 2 }.fetch(point, 0)
    outer = point == 'outer-leave'
    env = BranchSamples.environment(n, jumps: true, specialized: specialized, handler_jumps: true, nested: true)
                       .merge('QUENEAU_TEST_UNWIND' => outer ? 'method-leave' : point,
                              'QUENEAU_TEST_SECOND' => outer ? '1' : nil)
    trace = Dir.mktmpdir do |dir|
      variant = adjacent ? 'adjacent' : 'separate'
      files, log, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples', dir, variant)
      abort log unless status.success?

      verify(files.lines(chomp: true), log, adjacent) if point == 'normal' && !specialized
      log
    end

    observations(trace)
  end

  def self.observations(trace)
    key = nil
    trace.each_line(chomp: true).with_object({}) do |line, rows|
      case line
      when /\AS (\d) (\w+)\z/
        key = [Regexp.last_match(1).to_i, Regexp.last_match(2).to_sym]
        rows[key] = []
      when /\AH (\w+) \d+\z/ then rows.fetch(key) << "H #{Regexp.last_match(1)}"
      when /\A[BKPQR]( |\z)/ then rows.fetch(key) << line
      end
    end
  end

  def self.verify(files, trace, adjacent)
    answer = NumberInputs.inspect_pair(files, ['numeric-predicates'], mode: 1_073_741_824)
    number, tail = answer.fetch('sites')
    abort answer.inspect unless answer.fetch('changed') == (adjacent ? 1 : 2) &&
                                number.fetch('requires') == ['numeric-predicates'] &&
                                tail.fetch('requires').empty? && tail.fetch('change') == 'unreachable-tail'
    verify_adjacent(number, tail) if adjacent

    number.dig('assigned_number', 'read_pc').each_with_index do |pc, side|
      rows = trace.split("S #{side} normal\n").fetch(1).split(/^R /).first.lines(chomp: true)
      key = side.zero? ? 'before' : 'after'
      verify_ops(rows, pc, tail.fetch("#{key}Ops"), adjacent ? %w[t f] : ['object'])
    end
  end

  def self.verify_adjacent(number, tail)
    abort 'different methods' unless number.fetch('record') == tail.fetch('record')
    %w[before after].each do |side|
      abort 'not adjacent' unless number.fetch(side).last == tail.fetch(side).first
    end
  end

  def self.verify_ops(rows, read_pc, ops, expected)
    abort 'missing numeric reads' unless rows.count("I #{read_pc} getlocal_WC_0") == 2
    prefix = "I #{ops.first.fetch('pc')} leave "
    leaves = rows.filter_map { |line| line.delete_prefix(prefix) if line.start_with?(prefix) }
    abort 'lost leave' unless leaves == expected
    executed = rows.map { |row| row.split.take(3) }
    ops.drop(1).each do |op|
      abort 'executed a dead instruction' if executed.include?(['I', op.fetch('pc').to_s, op.fetch('op')])
    end
  end

  def self.normal(rows)
    { normal: 'R [[true, false], [1, 2, :ensure]]',
      once: 'R [[true, nil], [1, :ensure]]',
      retry: 'R [[true, false], [1, 2, :retry, 3, 4, :ensure]]',
      failure: 'R ["ArgumentError", [1, 2, :ensure]]' }.each do |kind, result|
      abort "unexpected #{kind}" unless rows.fetch([0, kind]).last == result
    end
    # Only the second call violates the numeric-result premise.
    abort 'missed the second call' unless rows.fetch([0, :invalid]).last == 'R [[true, false], [1, 2, :ensure]]'
    abort 'missed the failed premise' unless rows.fetch([1, :invalid]).last == 'R ["NoMethodError", [1, 2, :ensure]]'
  end

  def self.check(ruby, adjacent: false)
    POINTS.product([false, true]).sum do |point, specialized|
      rows = collect(ruby, point, specialized, adjacent)
      CASES.each do |kind|
        l, r = [0, 1].map { |side| rows.fetch([side, kind]) }
        abort "#{kind} at #{point}: #{l.inspect} #{r.inspect}" unless l == r && l.last.start_with?('R ')
      end
      point == 'normal' ? normal(rows) : interrupted(rows, point)
      CASES.length
    end
  end

  def self.interrupted(rows, point)
    kind, effects = { 'first' => [:normal, [:ensure]], 'second' => [:once, [1, :ensure]],
                      'method-leave' => [:normal, [1, :ensure]], 'outer-leave' => [:normal, [1, 2, :ensure]],
                      'method-pop' => [:retry, [1, 2, :ensure]], 'rescue-pop' => [:retry, [1, 2, :retry, :ensure]],
                      'ensure-pop' => [:failure, [1, 2, :ensure]] }.fetch(point)
    abort "missed interrupt at #{point}" unless rows.fetch([0, kind]).last == "R #{['Interrupt', effects].inspect}"
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV.first == '--samples'
  ComposedCalls.samples(ARGV.fetch(1), ARGV[2] == 'adjacent')
elsif $PROGRAM_NAME == __FILE__
  require_relative 'number_inputs'
  require_relative 'branch_samples'
  puts "#{ComposedCalls.check(ARGV.fetch(0))} paired runs with calls, retries, effects and polls"
  puts "#{ComposedCalls.check(ARGV.fetch(0), adjacent: true)} paired runs with an adjacent comparison and return"
end
