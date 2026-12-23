# frozen_string_literal: true

module Queneau
  # Only the verifier runs outside the main Ractor. Each file keeps the same
  # worker while its reference advances after each accepted edit.
  class VerificationPool
    # The serial path runs directly, without a Fiber or a worker Ractor.
    module Local
      def self.parse(...)
        Verifier.parse(...)
      end

      def self.verifier(...)
        Verifier.new(...)
      end
    end

    def self.open(jobs)
      pool = new(jobs)
      begin
        yield pool
      ensure
        pool.close
      end
    end

    def initialize(jobs = 1)
      @jobs = jobs
      @workers = []
    end

    def map(items, &block)
      return items.map { |item| block.call(item, Local, 0) } if @jobs == 1

      items.each_slice(@jobs).flat_map { |batch| run_batch(batch, &block) }
    end

    def close
      @workers.each(&:close)
    end

    private

    # Fibers stay on the main Ractor. A file yields while awaiting a
    # verifier or RuboCop reply. Resume and report in input order.
    def run_batch(batch)
      results = Array.new(batch.size)
      errors = Array.new(batch.size)
      tasks = batch.each_with_index.map do |item, index|
        worker = @workers[index] ||= Worker.new
        Fiber.new do
          results[index] = yield(item, worker, index)
        rescue StandardError, SyntaxError, LoadError => e
          errors[index] = e
        end
      end
      until tasks.empty?
        tasks.each(&:resume)
        tasks.select!(&:alive?)
      end
      # A later path can fail before an earlier comparison has replied.
      first_error = errors.compact.first
      raise first_error if first_error

      results
    end

    # Only source strings, paths and comparison flags cross the Ractor boundary.
    class Worker
      def self.serve(port)
        verifier = nil
        while (message = Ractor.receive)
          begin
            action, text, path, options = message
            case action
            when :parse
              Verifier.parse(text, path)
            when :prepare
              verifier = Verifier.new(text, path, **options)
            when :compare
              port.send(verifier.compare(text))
              next
            else
              raise Error, 'unknown verification request'
            end
            port.send(nil)
          rescue StandardError => e
            port.send(e)
          end
        end
      end

      def initialize
        @replies = Ractor::Port.new
        @ractor = start
      end

      def parse(text, path)
        request(:parse, text, path)
      end

      def verifier(text, path, **options)
        request(:prepare, text, path, options)
        self
      end

      def difference(candidate)
        compare(candidate).reason
      end

      def compare(candidate)
        request(:compare, candidate)
      end

      def close
        @ractor.send(nil)
        @ractor.join
      rescue Ractor::ClosedError
        # The worker already terminated. Its caller reports the failure.
      ensure
        @replies.close
      end

      private

      def start
        # Keep MRI's one-time Ractor notice out of the JSON Lines stream.
        experimental = Warning[:experimental]
        Warning[:experimental] = false
        Ractor.new(@replies, name: 'queneau-verifier') { |port| Worker.serve(port) }
      ensure
        Warning[:experimental] = experimental
      end

      def request(*message)
        @ractor.send(message)
        Fiber.yield
        sender, value = Ractor.select(@replies, @ractor)
        raise Error, 'verification worker exited unexpectedly' if sender == @ractor
        raise value if value.is_a?(Exception)

        value
      rescue Ractor::ClosedError
        raise Error, 'verification worker closed unexpectedly'
      end
    end
  end
end
