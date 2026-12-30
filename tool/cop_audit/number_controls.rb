# frozen_string_literal: true

require_relative 'number_intervals'

module CopAudit
  # Run controls that do not override any built-in operation. Freeze
  # the seven inputs before launching a separate, unbundled Ruby.
  class NumberControls
    PROGRAM = <<~'RUBY'
      require 'digest/sha2'
      require 'json'
      require 'rubygems'

      require File.realpath('lib/time.rb')
      raise unless Time.method(:parse).source_location.first == File.realpath('lib/time.rb')

      def times
        inputs = {
          '01-31 23:30:00 -0100' => '02-01 00:30:00',
          '04-01 00:30:00 +0100' => '03-31 23:30:00',
          '01-31 22:30:00 -0100' => '01-31 23:30:00',
          '04-01 01:30:00 +0100' => '04-01 00:30:00'
        }
        rows = Hash.new(0)
        (2000..2399).to_a.product(inputs.keys, [:parse, :strptime], [:to_i, :to_s]).each do |year, input, method, mode|
          args = ["#{year}-#{input}"]
          args << '%Y-%m-%d %H:%M:%S %z' if method == :strptime
          expected = inputs.fetch(input)
          kind = input[0, 5] == expected[0, 5] ? 'same' : 'cross'
          begin
            stamp = Time.public_send(method, *args, &mode).getutc.to_s
            raise stamp unless stamp == "#{year}-#{expected} UTC"
            rows["#{kind}_#{mode}_ok"] += 1
          rescue NoMethodError => e
            raise unless mode == :to_s && e.name == :zero? && e.receiver.is_a?(String)
            call = e.backtrace_locations.first
            raise unless call.path == File.realpath('lib/time.rb') && call.base_label == 'month_days'

            rows["#{kind}_#{mode}_missing"] += 1
          end
        end
        rows
      end

      def addresses
        require File.realpath('lib/ipaddr.rb')
        count = 0
        names = [[Socket::AF_INET, 32], [Socket::AF_INET6, 128]].flat_map do |family, size|
          address = IPAddr.new(0, family)
          (0..size).to_a.product([:to_i, :to_s]).each do |n, convert|
            masked = address.mask(n.public_send(convert))
            raise n.to_s unless masked.prefix == n && masked.unspecified? == (n == size)
            count += 1
          end
          [nil, false].map do |bad|
            address.mask(bad)
            raise 'invalid mask accepted'
          rescue NoMethodError => e
            raise unless e.receiver.equal?(bad) && e.backtrace_locations.first.base_label == 'mask!'
            e.name
          end
        end
        [count, names]
      end

      def priorities
        require File.realpath('lib/resolv.rb')
        svc = Resolv::DNS::Resource::IN::SVCB
        target = Resolv::DNS::Name.create('example.')
        (0..65535).count do |n|
          record = svc.new(n, target)
          raise n.to_s unless record.alias_mode? == n.zero? && record.service_mode? == n.positive?
          true
        end
      end

      def primes
        require File.realpath('prime-0.1.4/lib/prime.rb')
        raise unless Integer.instance_method(:prime?).source_location.first == File.realpath('prime-0.1.4/lib/prime.rb')

        sieve = Array.new(65_535, true)
        sieve[0] = sieve[1] = false
        (2..255).each { |n| (n * n).step(65_534, n) { |i| sieve[i] = false } if sieve[n] }
        list = sieve.each_index.select do |i|
          raise "wrong primality #{i}" unless i.prime? == sieve[i]
          sieve[i]
        end
        seq = Prime::TrialDivision.send(:new)
        list.each_with_index { |n, index| raise "trial #{index}" unless seq[index] == n }
        [sieve.size, list.size]
      end

      def decimal
        gem 'bigdecimal', '4.1.3'
        $LOAD_PATH.unshift(File.realpath('bigdecimal-4.1.3/lib'))
        require 'bigdecimal'
        require 'bigdecimal/math'
        raise unless BigDecimal.instance_method(:power).source_location.first == File.realpath('bigdecimal-4.1.3/lib/bigdecimal.rb')
        raise unless BigMath.method(:sin).source_location.first == File.realpath('bigdecimal-4.1.3/lib/bigdecimal/math.rb')

        powers = (1..20).to_a.product((1..20).to_a).map do |m, n|
          v = BigDecimal((-m).to_s).power(n, 50)
          raise "wrong power #{m}, #{n}" unless v == (-m)**n
          v.to_s
        end
        sins = (-80..80).to_a.product([8, 16, 24]).map { |n, p| BigMath.sin(BigDecimal(n.to_s) / 4, p).to_s }
        [powers.size, sins.size, Digest::SHA256.hexdigest(JSON.generate([powers, sins]))]
      end

      puts JSON.generate(times: times, addresses: addresses, priorities: priorities, primes: primes, decimal: decimal)
    RUBY

    def self.check(base)
      files = NumberIntervals::TRIALS.keys.sort.to_h { |path| [path, File.binread(File.join(base, path))] }
      digest = Pristine.fingerprint(files)
      version = digest == NumberRevision::BASE ? 'distribution' : NumberRevision::VERSIONS.fetch(digest)
      Dir.mktmpdir('queneau-controls-') do |dir|
        files.each do |path, bytes|
          file = File.join(dir, path)
          FileUtils.mkdir_p(File.dirname(file))
          File.binwrite(file, bytes)
        end
        run(dir, version)
      end
    end

    def self.run(dir, version)
      env = DistributionTests::ENVIRONMENT.merge('BUNDLER_SETUP' => nil, 'TZ' => 'UTC')
      out, err, status = Open3.capture3(env, RbConfig.ruby, '--disable-gems', '-e', PROGRAM, chdir: dir)
      raise "#{version} #{err}" unless err.empty? && status.success?

      results = JSON.parse(out)
      time_version = NumberRevision.reference(version, 'lib/time.rb')
      other = [37, 30].include?(time_version) ? 'cross_to_s_missing' : 'cross_to_s_ok'
      times = { 'same_to_i_ok' => 1600, 'same_to_s_ok' => 1600, 'cross_to_i_ok' => 1600, other => 1600 }
      raise out unless results.fetch('times') == times

      method = [37, 36].include?(NumberRevision.reference(version, 'lib/ipaddr.rb')) ? 'negative?' : '<'
      raise out unless results.fetch('addresses') == [324, [method] * 4]

      puts JSON.generate(results.merge(version: version))
      results.except('times', 'addresses')
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby number_controls.rb DISTRIBUTION FINAL_TREE...' if ARGV.size < 2
  abort 'different results for ordinary numbers' unless ARGV.map { |dir| CopAudit::NumberControls.check(dir) }.uniq.one?
end
