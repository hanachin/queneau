# frozen_string_literal: true

# The same fixed pair on ordinary MRI (TracePoint) and on the measured
# VM (one Interrupt at leave). Keep the source under test free of probes.
module ReturnInterrupt
  BEFORE = <<~RUBY
    def probe
      return true
    rescue Interrupt
      :caught
    end
  RUBY
  AFTER = BEFORE.sub('return ', '').freeze
  PATH = '<queneau-vm-test>'

  def self.call(target)
    target.probe
  rescue Interrupt
    :escaped
  end

  def self.trace(source)
    target = Class.new { class_eval(source, PATH, 1) }.new
    fired = false
    trace = TracePoint.new(:return) do |event|
      next unless event.self.equal?(target) && event.method_id == :probe && !fired

      fired = true
      raise Interrupt
    end
    result = trace.enable { call(target) }
    raise 'no return event' unless fired

    result
  end

  def self.sample
    [BEFORE, AFTER].each do |source|
      klass = "class ReturnExample\n#{source}end"
      RubyVM::InstructionSequence.compile_prism(klass, PATH, PATH).eval
      puts call(ReturnExample.new)
    end
  end

  def self.observe(ruby, point)
    env = { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_UNWIND' => point, 'RUBYOPT' => nil }
    out, log, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--sample')
    raise log unless status.success?

    [out.lines(chomp: true), log.lines.grep(/^H rescue /).size]
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--sample']
  ReturnInterrupt.sample
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  target = ARGV.fetch(0)
  abort 'unexpected normal return' unless ReturnInterrupt.observe(target, 'observe') == [%w[true true], 0]
  abort 'unexpected handler' unless ReturnInterrupt.observe(target, 'method-leave') == [%w[caught escaped], 1]

  puts 'return interrupt caught before correction, escaped after correction'
end
