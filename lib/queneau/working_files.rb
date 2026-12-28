# frozen_string_literal: true

require 'digest/sha2'
require 'fileutils'
require 'tempfile'

module Queneau
  # Keep changes in memory until every pass has finished so a failed
  # comparison or a cycle never writes a partially corrected source.
  class WorkingFiles
    def initialize(options, pool, input)
      @options = options
      @pool = pool
      @input = input
      @stdin = options[:stdin]
      @preview = options[:preview] || options[:diff]
    end

    def open
      yield
      @pool.finish!
      return @current.fetch(@stdin) if @stdin
      return patch if @options[:diff]

      write_changes unless @preview
      nil
    end

    def origin
      return { mode: 'stdin' } if @stdin

      { mode: @preview ? 'preview' : 'write' }
    end

    def targets(inspector)
      @original = @stdin ? read_input : read_files(inspector)
      @current = @original.dup
      @pool.types&.workspace&.directory(@current)
      @digests = @current.transform_values { |text| Digest::SHA256.digest(text) }
      return [] if @stdin && !inspector.stdin_target?(@stdin, @original.fetch(@stdin))

      @current.keys
    end

    def read(path)
      @current.fetch(path)
    end

    def stage(edits)
      if @pool.types
        @pool.types.workspace.staging(edits) { verify_edits(edits) }
      else
        verify_edits(edits)
      end
      edits.each do |path, versions|
        @current[path] = versions.last
        @digests[path] = Digest::SHA256.digest(versions.last)
      end
    end

    def state
      Digest::SHA256.hexdigest(@digests.values.join)
    end

    def record(*)
      @pool.explainer&.take || {}
    end

    def summary
      { changed: changed.size, commits: 0 }
    end

    private

    def verify_edits(edits)
      @pool.map(edits) do |(path, versions), worker|
        raise Error, "changed during analysis: #{path}" unless read(path) == versions.first

        Verifier.verify_steps!(versions, path, worker, explain: @pool.explainer, **@options.fetch(:verification))
      end
    end

    def read_input
      { @stdin => @input.read.dup.force_encoding(Encoding::UTF_8) }
    end

    def read_files(inspector)
      paths = @options.fetch(:paths)
      paths.each do |path|
        raise Error, "path not found: #{path}" unless File.exist?(path)
      end
      inspector.targets(paths: paths).to_h do |path|
        [path, File.binread(path).force_encoding(Encoding::UTF_8)]
      end
    end

    def changed
      @changed ||= @current.keys.reject { |path| @current.fetch(path) == @original.fetch(path) }
    end

    def check_source!(path)
      unless File.file?(path) && File.realpath(path) == File.expand_path(path) &&
             File.binread(path) == @original.fetch(path).b
        raise Error, "changed during analysis: #{path}"
      end
      raise Error, "not writable: #{path}" unless File.writable?(path)
      raise Error, "refusing to replace hard link: #{path}" if File.stat(path).nlink > 1
    end

    def write_changes
      # Prepare every replacement before the first rename, then check again
      # in case an editor saved the file during analysis.
      pending = {}
      changed.each do |path|
        check_source!(path)
        tmp = Tempfile.create('.queneau-', File.dirname(path), binmode: true)
        pending[path] = tmp
        tmp.write(read(path))
        tmp.chmod(File.stat(path).mode & 0o777)
        tmp.close
      end
      pending.each do |path, tmp|
        check_source!(path)
        File.rename(tmp.path, path)
      end
    ensure
      pending&.each_value do |tmp|
        tmp.close
        FileUtils.rm_f(tmp.path)
      end
    end

    def patch
      return '' if changed.empty?

      Dir.mktmpdir('queneau-diff-') do |dir|
        changed.each do |path|
          write_snapshot(dir, 'a', path, @original.fetch(path))
          write_snapshot(dir, 'b', path, read(path))
        end
        diff, error, status = Open3.capture3(Repository::GIT_ENV, 'git', 'diff', '--no-index', '--no-prefix',
                                             '--no-ext-diff', '--no-textconv', '--no-color', '--', 'a', 'b',
                                             chdir: dir, binmode: true)
        raise Error, "git diff failed: #{error.strip}" unless [0, 1].include?(status.exitstatus)

        diff
      end
    end

    def write_snapshot(dir, side, path, text)
      file = File.join(dir, side, path)
      FileUtils.mkdir_p(File.dirname(file))
      File.binwrite(file, text)
      File.chmod(File.stat(path).mode & 0o777, file)
    end
  end
end
