# frozen_string_literal: true

require 'digest/sha2'
require 'json'
require 'open3'
require 'tmpdir'

module CopAudit
  # Only the recorded Matrix and Jacobian sources run in fresh child VMs.
  # Count String#+ with and without raising on the second call.
  class StringCopyObservations
    PATHS = %w[matrix-0.4.3/lib/matrix.rb matrix-0.4.3/lib/matrix/version.rb
               bigdecimal-4.1.3/lib/bigdecimal/jacobian.rb].freeze
    ORIGINAL = %w[4edcd8831cd9e59e97df4d6d42e05e41924f93952659bca1f892916e135c9f01
                  9031e340eda3928a99498588345810108e95a52b3556878974c6396dda52d019
                  32294938ef0a12514434e2dd0a2a5d33e1f7d6e12d4d9ab549aa718e5cdefc70].freeze
    EDITED = %w[38d4766b6dd64c705ac921e67d8d16ca40e6557fa1b44f147bff5dd1cb6919f3
                85cfb5dba5604338bba5e8eabbcb5c3d36470dcfa24e53ea1b43a28b86af5b0e
                5f08f886ab63f13002b5bdbb5ec13935e3d840b77afcb5a7c08fe6b68bf0c1d7].freeze
    NO_S = EDITED.dup.tap { |set| set[0] = '3334f39ef151913ee48d5ddf689d52b70359eed38af44503df0bd7e2583fb57f' }.freeze
    INPUTS = { empty: [], integer: [42], absent: [nil], ascii: ['a'.b], text: %w[abc あ], nul: ["\0"],
               bool: [true, false], binary: ["\xff".b], raw: ["\x80".b.force_encoding('UTF-8')],
               wide: ['x'.encode('UTF-16LE')], incompatible: ['あ', "\xff".b] }.freeze

    Cell = Data.define(:events, :value) do
      def to_s
        events << 'to_s'
        raise IOError, 'cell raised' if value == :error

        value
      end
    end

    # One update, one failure, or all 100 attempts before the message.
    Function = Data.define(:mode, :log) do
      def one = 1.0
      def two = 2.0
      def ten = 10.0
      def zero = 0.0
      def eps = 1.0e-8

      def values(point)
        log[0] += 1
        raise IOError, 'function raised' if mode == :fail

        mode == :constant ? [3, 4] : point.map { |n| n * 2 }
      end
    end

    def initialize(mode)
      @mode = mode
      @rows = {}
    end

    def observe(name, log = [], &block)
      calls = 0
      trace = TracePoint.new(:c_call) do |event|
        next unless event.defined_class == String && event.method_id == :+

        calls += 1
        raise IOError, 'second string addition' if @mode == 'raise' && calls == 2
      end
      result = @mode == 'off' ? block.call : trace.enable(&block)
      result = [result.bytes, result.encoding.name, result.valid_encoding?, result.frozen?] if result.is_a?(String)
    rescue StandardError => e
      result = [e.class.name, e.message]
    ensure
      @rows[name] = [log, result, calls]
    end

    def run
      input = INPUTS.merge(convert: ['あ'], error: [:error])
      input.each do |name, list|
        log = []
        list = [Cell.new(log, list.first)] if %i[convert error].include?(name)
        observe(name, log) { Vector.elements(list).to_s }
      end
      %i[constant linear fail].product([0, 1]).each do |mode, i|
        x = [1.5, 2.0]
        log = [0, x]
        observe("#{mode}#{i}", log) { Jacobian.dfdxi(Function.new(mode, log), [3, 4], x, i) }
      end
      @rows
    end

    def self.inputs(root, side)
      sources = PATHS.map { |p| File.binread(File.join(root, p)).force_encoding(Encoding::UTF_8) }
      known = side == 'base' ? [ORIGINAL] : [EDITED, NO_S]
      abort 'unknown input' unless known.include?(sources.map { |s| Digest::SHA256.hexdigest(s) })

      sources
    end

    def self.sample(root, side, specialized)
      sources = inputs(root, side)
      require 'rubygems'
      gem 'bigdecimal', '4.1.3'
      require 'bigdecimal'
      options = specialized == 'yes' ? {} : { specialized_instruction: false }
      Dir.mktmpdir do |dir|
        Dir.mkdir(File.join(dir, 'matrix'))
        File.write(File.join(dir, 'matrix/version.rb'), sources[1])
        load_pair(sources, dir, options)

        puts JSON.generate(%w[off count raise].map { |mode| new(mode).run })
      end
    end

    def self.load_pair(sources, dir, options)
      [0, 2].each do |i|
        path = File.join(dir, File.basename(PATHS[i]))
        RubyVM::InstructionSequence.compile_prism(sources[i], path, path, 1, options).eval
      end
      abort 'wrong matrix' unless Vector.instance_method(:to_s).source_location.first == File.join(dir, 'matrix.rb')
      abort 'wrong jacobian' unless Jacobian.method(:dfdxi).source_location.first == File.join(dir, 'jacobian.rb')
    end

    def self.collect(dir, side, specialized)
      env = { 'RUBYOPT' => nil, 'RUBYLIB' => nil, 'BUNDLER_SETUP' => nil }
      args = ['--sample', File.join(dir, side), side, specialized]
      out, err, status = Open3.capture3(env, RbConfig.ruby, __FILE__, *args)
      abort err unless status.success?

      validate(*JSON.parse(out))
    end

    def self.validate(off, count, interrupted)
      abort 'unexpected cases' unless off.size == 19 && off.keys == count.keys && off.keys == interrupted.keys
      off.each do |name, row|
        abort name unless row.take(2) == count.fetch(name).take(2)
        expected = count.fetch(name).last == 2 ? ['IOError', 'second string addition'] : row[1]
        abort name unless interrupted.fetch(name) == [row.first, expected, count.fetch(name).last]
      end
      [off, count]
    end

    def self.control(rows)
      abort 'missing conversion' unless rows.dig('convert', 0) == ['to_s']
      abort 'missing conversion error' unless rows.dig('error', 1) == ['IOError', 'cell raised']
      abort 'missing retry' unless rows.dig('constant0', 0, 0) == 100
      abort 'missing message' unless rows.dig('constant1', 1, 1) == 'Singular Jacobian matrix. No change at x[1]'
      abort 'wrong encoding' unless rows.dig('binary', 1, 1) == 'ASCII-8BIT'
      abort 'missing encoding error' unless rows.dig('wide', 1, 0) == 'Encoding::CompatibilityError'
    end

    def self.check(dir)
      %w[yes no].each do |specialized|
        original, plus = collect(dir, 'base', specialized)
        corrected, after = collect(dir, 'all/work', specialized)
        abort 'different results' unless original == corrected
        control(original)
        abort 'wrong call count' unless plus.values.count { |r| r.last == 2 } == 12
        abort 'unexpected addition' unless after.values.all? { |r| r.last.zero? }

        puts "specialized=#{specialized} 19 equal results, 12 differences with exceptions on the second +"
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.first == '--sample'
    CopAudit::StringCopyObservations.sample(*ARGV.drop(1))
  else
    CopAudit::StringCopyObservations.check(ARGV.fetch(0))
  end
end
