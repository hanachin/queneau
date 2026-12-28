# frozen_string_literal: true

# Execute fixed examples only, in a separate instrumented interpreter.
# The ordinary checker never evaluates the code it compares.
class Omission
  PATH = '<queneau-vm-test>'
  PAIR = ['def label = current_user && current_user.name', 'def label = current_user&.name'].freeze
  GOOD = %i[ordinary absent initial downstream].freeze
  CONTROLS = %i[reference effect exception falsy poll].freeze
  DRIVER = File.expand_path('../.lake/build/bin/omission-check', __dir__)

  # Two instances of one class expose a change in reference through #name.
  class User
    def initialize(number, events, fail)
      @number = number
      @events = events
      @fail = fail
    end

    def name
      @events << :name
      raise ArgumentError if @fail

      @number
    end
  end

  def load_user
    @events << :fill
    raise ArgumentError if @sample == :initial
    return nil if @sample == :absent
    return false if @sample == :falsy

    User.new(41, @events, @sample == :downstream)
  end

  def current_user
    return @cached = load_user unless @cached

    case @sample
    when :reference then return User.new(42, @events, false)
    when :effect then @events << :write
    when :exception then raise ArgumentError
    end
    @cached
  end

  def result
    label.inspect
  rescue ArgumentError, NoMethodError, Interrupt => e
    e.class.name
  end

  def sample(input)
    @sample = input
    @events = []
    "#{result} #{@events.join(',')}"
  end

  class Poll < Omission; end

  def self.samples(dir)
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    getter = 'class Omission::Poll; def current_user; @cached ||= load_user; end; end'
    RubyVM::InstructionSequence.compile_prism(getter, PATH, PATH, 1, options).eval
    PAIR.each_with_index do |body, side|
      iseq = RubyVM::InstructionSequence.compile_prism(body, PATH, PATH, 1, options)
      file = File.join(dir, "method-#{options.empty? ? :normal : :generic}-#{side}.#{iseq.source_hash}")
      File.binwrite(file, iseq.to_binary)
      puts file
      iseq.eval
      (GOOD + CONTROLS).each do |key|
        warn "S #{side} #{key}"
        warn "R #{(key == :poll ? Poll : self).new.sample(key)}"
      end
    end
  end

  def self.collect(ruby, dir, injection, specialized)
    env = BranchSamples.environment(injection, specialized: specialized)
    files, trace, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples', dir)
    abort trace unless status.success?

    [files.lines(chomp: true), decode(trace)]
  end

  # The caller model treats a method invocation as one primitive. Keep
  # the getter's branch poll, even when the getter exits exceptionally.
  def self.caller_trace(row)
    inside = false
    row.reject do |line|
      inside = true if line == 'I 0 getinstancevariable'
      omit = inside && line.start_with?('I ')
      inside = false if line.include?(' leave ')
      omit
    end
  end

  def self.decode(trace)
    row = nil
    trace.lines.each_with_object({}) do |line, rows|
      case line
      when /^S (\d+) (\w+)$/ then row = rows["#{Regexp.last_match(1)}:#{Regexp.last_match(2)}"] = []
      when /^I / then row&.push(line.chomp)
      when /^[QR] / then row << line.chomp
      end
    end
  end

  def self.predict(files)
    out, err, status = Open3.capture3(DRIVER, *files)
    abort err unless status.success?

    out.lines.map { |line| JSON.parse(line) }
  end

  def self.observed(rows)
    rows.transform_values { |row| row.grep(/^[QR] /) }
  end

  def self.compare(rows, inject)
    GOOD.each do |key|
      abort "unexpected difference #{key}" unless rows.fetch("0:#{key}") == rows.fetch("1:#{key}")
    end
    CONTROLS.each do |key|
      abort "lost difference #{key}" if rows.fetch("0:#{key}") == rows.fetch("1:#{key}")
    end
    same = rows.fetch('0:poll').last == rows.fetch('1:poll').last
    abort 'wrong interrupt delivery' unless same == inject.zero?
  end

  def self.check(ruby, dir)
    predictions = nil
    [0, 1].product([false, true]).sum do |inject, specialized|
      files, raw = collect(ruby, dir, inject, specialized)
      predictions ||= predict(files)
      rows = raw.transform_values { |row| caller_trace(row) }
      expected = predictions.fetch(inject)
      abort 'missing sample' unless rows.size == 2 * (GOOD.size + CONTROLS.size)
      abort 'MRI trace differs from checked caller model' unless specialized || rows == expected
      abort 'wrong outcome or poll' unless observed(rows) == observed(expected)
      compare(observed(rows), inject)
      rows.size
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV.first == '--samples'
  Omission.samples(ARGV.fetch(1))
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require 'json'
  require 'tmpdir'
  require_relative 'branch_samples'
  total = Dir.mktmpdir { |dir| Omission.check(ARGV.fetch(0), dir) }
  puts "#{total} omission cases checked, including a verified run through both changed paths"
end
