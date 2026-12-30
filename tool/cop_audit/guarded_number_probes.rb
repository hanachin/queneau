# frozen_string_literal: true

module CopAudit
  # These programs run against a single correction in a pinned source
  # file. They exercise the conditional inputs of the Lean experiment.
  module GuardedNumberProbes
    FILEUTILS = <<~RUBY
      require 'stringio'
      path = File.realpath(ARGV.fetch(0))
      require path
      raise unless FileUtils.method(:compare_stream).source_location.first == path
      Stat = Data.define(:blksize)
      Capacity = Data.define(:to_int)
      class Stream < StringIO
        attr_accessor :stat
      end
      rows = [nil, false, 0, 1, 8, Capacity.new(8), Object.new].map do |size|
        ['hi', 'hello'].map do |other|
          left = Stream.new('hello')
          left.stat = Stat.new(size)
          FileUtils.compare_stream(left, StringIO.new(other))
        rescue NoMethodError => e
          raise unless e.receiver.equal?(size)
          e.name
        rescue TypeError => e
          e.class.name
        end
      end
      puts JSON.generate(rows)
    RUBY

    STRPTIME = <<~RUBY
      ENV['TZ'] = 'UTC'
      path = File.realpath(ARGV.fetch(0))
      require path
      raise unless Time.method(:strptime).source_location.first == path
      counts = Hash.new(0)
      inputs = %w[0 1 -1 1000 -1000 12345 -12345 999999999].product(
        ['', '.0', '.100', '.123456789'], ['', ' +0900', ' -0500', ' +0000'], %w[%s %Q])
      inputs.each do |raw, fraction, zone, field|
        text = raw + fraction + zone
        fmt = field + (fraction.empty? ? '' : '.%N') + (zone.empty? ? '' : ' %z')
        parsed = Date._strptime(text, fmt)
        reads = []
        hook = TracePoint.new(:c_return) do |event|
          next unless event.path == path && event.method_id == :[] && event.self.is_a?(Hash)
          reads << [event.lineno, event.return_value.class, event.return_value]
        end
        value = hook.enable { Time.strptime(text, fmt) }
        expected = { seconds: 468, sec_fraction: 469, zone: 476 }.map do |key, line|
          [line, parsed[key].class, parsed[key]]
        end
        raise reads.inspect unless reads == expected
        seconds = parsed.fetch(:seconds)
        counts[seconds.class.name] += 1
        delta = parsed.fetch(:sec_fraction, 0)
        raise text unless value.to_r == seconds + (seconds < 0 ? -delta : delta)
        raise zone unless value.utc_offset == parsed.fetch(:offset, 0)
      end

      class Tick
        def <(other) = -1 < other
        def to_int = -1
        def to_r = Rational(-1, 1)
      end
      controls = [:observe, :key, :slot, :zone].map do |mode|
        first = second = nil
        hook = TracePoint.new(:line) do |event|
          next unless event.method_id == :strptime && event.path == path
          env = event.binding
          case event.lineno
          when 467 then first = env.local_variable_get(:d)
          when 468
            case mode
            when :key then first[:seconds] = Tick.new
            when :slot then env.local_variable_set(:d, first.merge(seconds: Tick.new))
            when :zone then first[:zone] = '-0500'
            end
            second = env.local_variable_get(:d)
          end
        end
        answer = begin
          t = hook.enable { Time.strptime('-1.100 +0900', '%s.%N %z') }
          [t.to_r.to_s, t.utc_offset]
        rescue NoMethodError => e
          raise unless e.receiver.is_a?(Tick)
          e.name
        end
        [first.equal?(second), answer]
      end
      puts JSON.generate([counts, *controls])
    RUBY
  end
end
