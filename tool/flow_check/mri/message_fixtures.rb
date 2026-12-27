# frozen_string_literal: true

require_relative 'factory_fixtures'

# BasicObject lets us intercept even the ArgumentError lookup in
# resolv.rb's original expression. Only the two closed strings run.
class MessageFixtures < BasicObject
  BEFORE = <<~RUBY
    # frozen_string_literal: true
    class MessageFixtures < BasicObject
      def self.create(arg)
        raise ArgumentError.new('IPv4 address with invalid value: ' + arg)
      end
    end
  RUBY
  AFTER = <<~'RUBY'
    # frozen_string_literal: true
    class MessageFixtures < BasicObject
      def self.create(arg)
        raise ArgumentError, "IPv4 address with invalid value: #{arg}"
      end
    end
  RUBY

  def self.const_missing(name)
    return super unless name == :ArgumentError

    ::FactoryFixtures.const_missing(:Problem)
  end

  def self.samples(side)
    %w[none lookup construct].product(['', '300.0.0.1', '日本語', "a\0b"]).map do |mode, arg|
      trace = ::FactoryFixtures.exercise(true, mode) { create(arg) }
      bytes = ::FactoryFixtures.argument&.bytes || []
      [side, mode, arg.bytes, trace, bytes]
    end
  end

  def self.run(dir)
    rows = []
    files = [BEFORE, AFTER].map.with_index do |src, i|
      code = ::RubyVM::InstructionSequence.compile_prism(src, '<message>', '<message>', 1,
                                                         specialized_instruction: false)
      file = ::File.join(dir, "message#{i}.#{code.source_hash}")
      ::File.binwrite(file, code.to_binary)
      code.eval
      rows.concat(samples(i))
      singleton_class.send(:remove_method, :create)
      file
    end
    [files, rows]
  end
end
