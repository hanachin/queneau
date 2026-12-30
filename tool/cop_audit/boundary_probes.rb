# frozen_string_literal: true

module CopAudit
  # Inputs for the 25 number: sites in the combined 37-declaration history.
  # The second run deliberately changes one input or the producer of a
  # value. All overrides are confined to a short-lived child interpreter.
  module BoundaryProbes
    IP = <<~RUBY
      class Address
        def to_i = self
        def negative? = false if TERM == '@addr'
        def <(n) = 0 < n
        def >(n) = 0 > n
        def ==(n) = 0 == n
        def coerce(n) = [n, 0]
      end
      def run(changed)
        family = [417, 689, 740].include?(LINE) ? Socket::AF_INET : Socket::AF_INET6
        arg = changed ? Address.new : 0
        case TERM
        when '@addr' then IPAddr.new(arg, family).unspecified?
        when 'addr' then IPAddr.new(arg, family).family == family
        when 'prefixlen' then IPAddr.new(0, family).mask(arg).prefix
        end
      end
    RUBY

    RESOLV = <<~RUBY
      def run(changed)
        value = Object.new
        def value.to_int = nil
        Resolv::DNS::Resource::IN::SVCB.new(changed ? value : 1, 'example.').alias_mode?
      end
    RUBY

    SHELL = <<~RUBY
      class Line < String
        def scan(pattern, &block)
          hit = pattern.match(self, 2)
          hit.define_singleton_method(:begin) { |_n| nil }
          frame = block.binding
          frame.local_variable_set(:hit, hit)
          frame.eval('$~ = hit')
          block.call(*hit.captures)
        end
      end
      def run(changed)
        Shellwords.shellsplit((changed ? Line : String).new('a "'))
      rescue ArgumentError => e
        raise unless e.message.start_with?('Unmatched quote at 2')
        e.class.name
      end
    RUBY

    CLOCK = <<~RUBY
      class Offset
        def <(n) = 0 < n
        def coerce(n) = [n, 0]
        def negative? = false if LINE == 178
      end
      class Zoned < Time
        def self.zone_offset(*) = Offset.new
      end
      class Year < String
        def %(n) = n == 400 ? super : to_i % n
      end
      class Tick
        def <(n) = -1 < n
        def to_int = -1
        def to_r = Rational(-1)
      end
      def run(changed)
        case TERM
        when '%'
          Time.parse('2025-02-28 23:30:00 -0100') do |y|
            next y unless changed
            COLUMN == 12 ? y.to_s : Year.new(y.to_s)
          end.getutc.to_s
        when 'off'
          (changed ? Zoned : Time).parse('2025-01-02 03:04:05 UTC', nil).to_s
        when 'seconds'
          if changed
            Date.singleton_class.prepend(Module.new do
              def _strptime(*) = super.merge(seconds: Tick.new)
            end)
          end
          Time.strptime('-1.100 +0000', '%s.%N %z').to_r.to_s
        end
      end
    RUBY
  end

  # Exercise the eight divisors in Integer#prime?, the two tests in
  # TrialDivision and both BigDecimal callers independently.
  module RemainderProbes
    MODULO = <<~RUBY
      def run(changed)
        matches = []
        if changed
          klass = LINE == 185 ? BigDecimal : Integer
          klass.prepend(Module.new do
            define_method(:%) do |arg|
              location = caller_locations(1, 1).first
              if location.path == PATH && location.lineno == AT && arg == DIVISOR
                matches << self.to_s
                nil
              else
                super(arg)
              end
            end
          end)
        end
        case LINE
        when 46, 47 then 101.prime?
        when 507, 509 then Prime::TrialDivision.send(:new)[26]
        when 185 then BigDecimal('-2').power(3).to_s('F')
        when 92 then BigMath.sin(BigDecimal('2'), 4).to_s('F')
        end
      ensure
        raise matches.inspect if changed && matches.size != 1
      end
    RUBY
  end
end
