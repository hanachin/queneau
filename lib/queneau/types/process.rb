# frozen_string_literal: true

require_relative 'project'

module Queneau
  module Types
    # Fixed commands, no shell, no project load path, no editor state or
    # Bundler activation. Both ordinary output and emitted files are bounded.
    class ProcessRunner
      LIMIT = 8 * 1024 * 1024
      SAFE_PATH = %r{\A[a-zA-Z0-9_][a-zA-Z0-9_.-]*(?:/[a-zA-Z0-9_][a-zA-Z0-9_.-]*)*\z}

      attr_reader :starts

      def initialize(timeout: 15)
        @timeout = timeout
        @starts = 0
      end

      def executable(name)
        dirs = environment.fetch('PATH').split(File::PATH_SEPARATOR)
        dirs.each do |dir|
          path = File.join(dir, name)
          return path if File.file?(path) && File.executable?(path)
        end
        raise Unavailable, "missing #{name}"
      end

      def open(files)
        Dir.mktmpdir('queneau-types-') do |dir|
          files.each do |path, text|
            raise Unavailable, 'unsupported analyzer path' unless SAFE_PATH.match?(path)

            dest = File.join(dir, path)
            FileUtils.mkdir_p(File.dirname(dest))
            File.binwrite(dest, text)
          end
          yield dir
        end
      rescue SystemCallError => e
        raise Unavailable, "analyzer failed (#{e.class})"
      end

      def run(dir, *command, output: nil)
        out = File.join(dir, '.stdout')
        err = File.join(dir, '.stderr')
        @starts += 1
        pid = Process.spawn(environment, *command, chdir: dir, unsetenv_others: true, pgroup: true,
                                                   rlimit_fsize: LIMIT, in: File::NULL, out: out, err: err)
        finish(pid)
        if output
          unless File.empty?(out) && read(err) == "Wrote #{output}\n"
            raise Unavailable,
                  'unexpected analyzer diagnostic'
          end

          return read(File.join(dir, output))
        end
        raise Unavailable, 'unexpected analyzer diagnostic' unless File.empty?(err)

        read(out)
      end

      def read(path)
        raise Unavailable, 'invalid analyzer output' unless File.file?(path) && !File.symlink?(path)

        result = File.binread(path, LIMIT + 1)
        unless result && result.bytesize <= LIMIT && result.force_encoding(Encoding::UTF_8).valid_encoding?
          raise Unavailable, 'empty, oversized or invalid analyzer output'
        end

        result
      end

      private

      def finish(pid)
        worker = Process.detach(pid)
        unless worker.join(@timeout)
          stop(pid)
          worker.join
          raise Unavailable, 'analyzer timed out'
        end
        raise Unavailable, 'unsuccessful analyzer exit' unless worker.value.success?
      end

      def stop(pid)
        Process.kill('KILL', -pid)
      rescue Errno::ESRCH
        nil
      end

      def environment
        @environment ||= begin
          env = defined?(Bundler) ? Bundler.unbundled_env : ENV.to_h
          base = env.slice('HOME', 'GEM_HOME', 'GEM_PATH')
          absolute = env.fetch('PATH', '').split(File::PATH_SEPARATOR).select do |path|
            path.start_with?('/') && !path.start_with?("#{Dir.pwd}/") && path != Dir.pwd
          end
          base.merge('PATH' => absolute.join(File::PATH_SEPARATOR), 'LANG' => 'C.UTF-8')
        end
      end
    end
  end
end
