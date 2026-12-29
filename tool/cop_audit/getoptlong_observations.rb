# frozen_string_literal: true

require 'digest/sha2'
require 'json'
require 'open3'

module CopAudit
  # The child accepts only the distribution and recorded check_pristine.sh
  # outputs. The negative control changes one comparison on those bytes.
  class GetoptLongObservations
    PATH = 'getoptlong-0.2.1/lib/getoptlong.rb'
    ORIGINAL = '6bc6ce036351b06a21dd52ea4751777b42d9aea2fc3cfc8412868b8631f97864'
    CORRECTED = %w[2f37d4608f6a108d3e342d7baa7febfebe28513e27410d2ef7926b96feefe756
                   ea02efbcba58cb9bda1b896f33e6540005be8e98a7ca51e60a2e0c9200868025
                   dd975b05efd0a97d16261a215a8a2c043ed33d834ffba8d0ac3db78c5d80c300].freeze
    WORDS = %w[-a -aa -b -bV -c -cV --alpha --beta --beta=V --count --count=V --a --bad -- file].freeze
    ENVIRONMENT = %w[BUNDLER_SETUP RUBYOPT RUBYLIB POSIXLY_CORRECT].to_h { |key| [key, nil] }.freeze

    def initialize(source, specialized, index: false)
      @hash = Digest::SHA256.hexdigest(source)
      abort 'unrecognized GetoptLong input' unless [ORIGINAL, *CORRECTED].include?(@hash)

      if index
        source = source.sub('key.index(pattern) == 0', 'key.index(pattern).zero?')
        raise 'missing index proposal' unless source.include?('key.index(pattern).zero?')
      end

      @lines = source.lines.filter_map.with_index { |line, index| index + 1 if line.include?('.length') }
      options = specialized ? {} : { specialized_instruction: false }
      RubyVM::InstructionSequence.compile_prism(source, PATH, PATH, 1, options).eval
    end

    def parser(order)
      options = GetoptLong.new(['--alpha', '-a', GetoptLong::NO_ARGUMENT], ['--apply', GetoptLong::NO_ARGUMENT],
                               ['--beta', '-b', GetoptLong::REQUIRED_ARGUMENT],
                               ['--count', '-c', GetoptLong::OPTIONAL_ARGUMENT])
      options.ordering = order
      options.quiet = true
      options
    end

    def trial(words, order)
      ARGV.replace(words)
      @reads = []
      options = parser(order)
      pairs = []
      error = nil
      begin
        while (token = options.get)
          pairs << token
        end
      rescue GetoptLong::Error => e
        error = [e.class.name, e.message]
      end
      [pairs, ARGV.dup, options.terminated?, error, @reads]
    end

    def trace_lengths(counts)
      TracePoint.new(:c_return) do |event|
        next unless event.method_id == :length && event.path == PATH

        counts[event.lineno] += 1
        @reads << [@lines.index(event.lineno), event.self.class.name, event.return_value]
      end
    end

    def abbreviation
      ARGV.replace(['--al'])
      GetoptLong.new(['--alpha', '-a', GetoptLong::NO_ARGUMENT]).get
    rescue NoMethodError => e
      [e.class.name, e.name, e.receiver.nil?]
    end

    def cases
      orders = [GetoptLong::PERMUTE, GetoptLong::REQUIRE_ORDER, GetoptLong::RETURN_IN_ORDER]
      counts = Hash.new(0)
      results = []
      trace_lengths(counts).enable do
        (0..3).each do |size|
          WORDS.repeated_permutation(size) do |words|
            orders.each { |order| results << trial(words, order) }
          end
        end
      end
      raise "missed a length site: #{counts}" unless counts.size == 15 && counts.keys.sort == @lines

      short = abbreviation
      second = [IOError, Interrupt, nil].map { |error| second_length(error) }
      { hash: @hash, reads: counts.sort, results: results, short: short, second: second }
    end

    # On the second read, fail inside the operand or return nil.
    # Only the latter violates the declared integer return.
    def second_length(error)
      ARGV.replace(['-a'])
      options = parser(GetoptLong::PERMUTE)
      calls = 0
      ARGV.define_singleton_method(:length) do
        calls += 1
        next super() unless calls == 2

        raise error if error
      end
      options.get
      raise 'second read was not tested'
    rescue ArgumentError, NoMethodError, IOError, Interrupt => e
      [calls, e.class.name, ARGV.dup]
    end

    def self.read(root, part, mode, action = '--samples')
      source = File.binread(File.join(root, part, PATH))
      command = [RbConfig.ruby, '--disable-gems', __FILE__, action, mode]
      out, err, status = Open3.capture3(ENVIRONMENT, *command, stdin_data: source)
      abort err unless status.success? && err.empty?

      JSON.parse(out, symbolize_names: true)
    end

    def self.compare(left, right)
      raise 'wrong versions' unless left[:hash] == ORIGINAL && CORRECTED.include?(right[:hash])
      raise 'different observations' unless left[:results] == right[:results]
      raise 'different calls' unless left[:reads].map(&:last) == right[:reads].map(&:last)

      [left, right].zip(%w[ArgumentError NoMethodError]).each do |row, invalid|
        expected = ['IOError', 'Interrupt', invalid].map { |name| [2, name, ['-a']] }
        raise 'different second call' unless row[:second] == expected
      end
    end

    def self.check(root, mode)
      left, right = %w[base all/work].map { |part| read(root, part, mode) }
      compare(left, right)
      invalid = read(root, 'all/work', mode, '--index')
      short = [left[:short], right[:short], invalid]
      expected = ['--alpha', '']
      raise 'unexpected abbreviation' unless short == [expected, expected, ['NoMethodError', 'zero?', true]]

      puts JSON.generate(hash: right[:hash], mode: mode, cases: right[:results].size,
                         calls: right[:reads].sum(&:last), sites: left[:reads].zip(right[:reads]),
                         second: [left[:second], right[:second]], short: short)
    end
  end
end

if $PROGRAM_NAME == __FILE__
  if %w[--samples --index].include?(ARGV.first)
    index = ARGV.first == '--index'
    sample = CopAudit::GetoptLongObservations.new($stdin.read, ARGV.last == 'default', index: index)
    puts JSON.generate(index ? sample.abbreviation : sample.cases)
  else
    abort 'Usage: ruby getoptlong_observations.rb HISTORIES' unless ARGV.size == 1
    %w[default generic].each { |mode| CopAudit::GetoptLongObservations.check(ARGV.first, mode) }
  end
end
