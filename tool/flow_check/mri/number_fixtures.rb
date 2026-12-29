# frozen_string_literal: true

# Only this fixed source is compiled and executed. Use a distinct value
# in the neighboring slot, and change the second invocation independently.
class NumberFixtures
  PATH = '<queneau-vm-test>'

  def self.source(after)
    <<~RUBY
      class NumberFixtures
        def run(xs)
          xs.visit do |x, i|
            begin
              event(x, :start)
              event(x, #{after ? 'i.zero?' : 'i == 0'} ? :zero : :nonzero)
            ensure
              event(x, :finish)
            end
          end
        end
      end
    RUBY
  end

  def visit
    yield 73, 0
    yield 74, @mode == 'nil' ? nil : 1
  end

  def event(value, kind)
    @trace << "#{kind}=#{value}"
    raise ArgumentError if @mode == 'raise' && value == 74 && kind == :start

    kind
  end

  def observe(mode)
    @mode = mode
    @trace = []
    result = begin
      run(self)
    rescue StandardError, Interrupt => e
      e.class
    end
    warn "R #{result} #{@trace.join(',')}"
  end

  def self.execute(dir, modes)
    [false, true].each do |after|
      code = RubyVM::InstructionSequence.compile_prism(source(after), PATH, PATH, 1, specialized_instruction: false)
      path = File.join(dir, "#{after}.#{code.source_hash}")
      File.binwrite(path, code.to_binary)
      puts path
      code.eval
      modes.each do |mode|
        warn "S #{after} #{mode}"
        new.observe(mode)
      end
    end
  end
end

NumberFixtures.execute(ARGV.shift, ARGV) if $PROGRAM_NAME == __FILE__
