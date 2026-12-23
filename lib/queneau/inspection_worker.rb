# frozen_string_literal: true

require 'socket'

module Queneau
  # Fork once after loading the project's configuration, before starting any
  # verifier Ractors. Each file stays on the same socket during reinspection.
  class InspectionWorker
    def self.open(inspector, size)
      return yield [inspector] if size <= 1

      raise Error, 'parallel inspection requires fork support' unless Process.respond_to?(:fork)

      workers = []
      begin
        size.times { workers << new(inspector, workers) }
        yield workers
      ensure
        workers.reverse_each(&:close)
      end
    end

    def initialize(inspector, previous)
      @socket, child = UNIXSocket.pair
      @pid = fork do
        @socket.close
        previous.each(&:disconnect)
        Server.new(inspector, child).run
        exit! 0
      end
    ensure
      child&.close
    end

    def disconnect
      @socket.close
    end

    def close
      disconnect
      Process.wait(@pid)
    end

    def discover(path, text)
      request('discover', path, text)
    end

    def propose(path, text, cop)
      corrected, count, unsafe = request('propose', path, text, cop)
      Inspector::Batch.new(corrected, count, unsafe, method(:rewrite))
    end

    private

    def rewrite(index)
      request('rewrite', index)
    end

    def request(*args)
      @socket.puts(JSON.generate(args))
      Fiber.yield
      line = @socket.gets
      raise Error, 'RuboCop worker stopped unexpectedly' unless line

      status, value = JSON.parse(line)
      raise Unsupported, value if status == 'skip'
      raise Error, value unless status == 'ok'

      value
    end

    # Correctors and their source buffers stay in this process. Send individual
    # rewrites only when the combined correction fails verification.
    class Server
      def initialize(inspector, socket)
        @inspector = inspector
        @socket = socket
      end

      def run
        while (line = @socket.gets)
          @socket.puts(JSON.generate(reply(*JSON.parse(line))))
        end
      rescue Errno::EPIPE, Errno::ECONNRESET
        # The caller cancelled the run.
      end

      private

      def reply(action, *)
        ['ok', dispatch(action, *)]
      rescue Unsupported => e
        ['skip', e.message]
      rescue StandardError, SyntaxError, LoadError => e
        ['error', ENV['QUENEAU_DEBUG'] ? e.full_message : e.message]
      end

      def dispatch(action, *)
        case action
        when 'discover' then @inspector.discover(*)
        when 'propose'
          @batch = @inspector.propose(*)
          [@batch.text, @batch.pending, @batch.unsafe]
        when 'rewrite' then @batch.rewrite.call(*)
        else raise Error, 'unknown RuboCop request'
        end
      end
    end
  end
end
