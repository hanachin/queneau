# frozen_string_literal: true

require 'etc'

module Queneau
  # Keep JSON Lines separate from source code and preview patches.
  class CLI
    def self.run(argv, out: $stdout, err: $stderr, input: $stdin)
      new(out, err, input).run(argv)
    end

    def initialize(out, err, input)
      @out = out
      @err = err
      @input = input
      jobs = Process.respond_to?(:fork) ? Etc.nprocessors : 1
      @options = { only: [], jobs: jobs, max_passes: 20, max_attempts: 4096 }
      @comparison = ComparisonOptions.new
    end

    def run(argv)
      parser = option_parser
      @comparison.register_legacy(parser.new)
      args = parser.parse(argv)
      parser.remove # Hide the compatibility options from --help.
      if @options[:info]
        @out.puts(@options[:info] == :version ? VERSION : parser)
        return 0
      end

      validate(args)
      @options[:verification] = checked_policy
      VerificationPool.open(@options[:jobs], lean: @comparison.lean, assume: @comparison.assume,
                                             types: @comparison.types, explain: @options[:explain]) do |pool|
        execute(pool)
      end
      0
    rescue StandardError, SyntaxError, LoadError => e
      report_error(e)
      2
    end

    private

    def report_error(error)
      @err.puts JSON.generate(error.row) if error.is_a?(Explanation::Rejected)
      @err.puts "queneau: #{error.message}"
      @err.puts error.full_message if ENV['QUENEAU_DEBUG']
    end

    def checked_policy
      policy = @comparison.policy
      parsers = @comparison.lean ? [] : Verifier.compilers(**policy)
      Bytecode.check!(parsers: parsers, flow: policy[:sources].intersect?(%w[flow guards]))
      policy
    end

    def execute(pool)
      if (mode = @options[:verify])
        verify_history(pool, mode)
      else
        io = @options[:diff] || @options[:stdin] ? @err : @out
        result = Runner.new(workspace(pool), @options, pool: pool) { |row| io.puts JSON.generate(row) }.run
        @out.write(result) if result
      end
    end

    # A late error from the checker invalidates the run. Do not print
    # "verified" before the process has acknowledged EOF and exited cleanly.
    def verify_history(pool, mode)
      pending = pool.mode.empty? ? nil : []
      history = CommitHistory.new(Repository.open)
      history.verify(@options[:range], mode: mode, pool: pool, **@options[:verification]) do |row|
        line = JSON.generate(row)
        pending ? pending << line : @out.puts(line)
      end
      pool.finish!
      @out.puts(pending) if pending
    end

    def workspace(pool)
      return GitRun.new(@options, pool) if @options[:commit] || @options[:head]

      WorkingFiles.new(@options, pool, @input)
    end

    def option_parser
      OptionParser.new do |cli|
        cli.require_exact = true
        cli.banner = 'Usage: queneau [options] [FILE_OR_DIRECTORY ...]'
        cli.separator '       queneau [options] --stdin PATH'
        cli.separator '       queneau [options] --commit[=cop|all] [--branch NAME]'
        cli.separator '       queneau [options] --verify[=cop|all] [BASE | BASE..TIP]'
        cli.separator 'By default, rewrite working files in place without staging or committing.'
        cli.on('--only COPS', Array, 'Restrict enabled cops to these full names') { |names| add_cops(names) }
        cli.on('-j N', '--jobs N', Integer, "Files to process at once (default: #{@options[:jobs]})") do |v|
          @options[:jobs] = v
        end
        add_modes(cli)
        @comparison.register(cli)
        add_limits(cli)
        cli.on('-v', '--version') { @options[:info] = :version }
        cli.on('-h', '--help') { @options[:info] = :help }
      end
    end

    def add_modes(cli)
      cli.on('--explain', 'Explain accepted and held changes in JSON reports') { @options[:explain] = true }
      cli.on('--preview', '--dry-run', 'Report decisions without writing files') { @options[:preview] = true }
      cli.on('--diff', 'Preview a patch on stdout and report decisions on stderr') { @options[:diff] = true }
      cli.on('--stdin PATH', 'Read stdin as PATH and write corrected source to stdout') { |v| @options[:stdin] = v }
      cli.on('--head', 'Preview committed HEAD instead of working files') { @options[:head] = true }
      cli.on('--commit[=cop|all]', /\A(?:cop|all)\z/, 'Commit once per cop (default) or once for all cops') do |mode|
        @options[:commit] = mode || 'cop'
      end
      cli.on('--branch NAME', 'With --commit, choose a local branch (default: current)') { |v| @options[:branch] = v }
      cli.on('--verify[=cop|all]', /\A(?:cop|all)\z/, 'Check each commit (default) or the combined diff',
             'Check BASE..HEAD or BASE..TIP. Omit BASE for HEAD alone.') { |v| @options[:verify] = v || 'cop' }
    end

    def add_limits(cli)
      cli.on('--max-passes N', Integer, 'Limit passes including final check (20)') { |v| @options[:max_passes] = v }
      cli.on('--max-attempts N', Integer, 'Limit candidates per file and cop per pass (4096)') do |v|
        @options[:max_attempts] = v
      end
    end

    def add_cops(names)
      raise Error, 'use full Department/Cop names' if names.empty? || !names.all? { |n| n&.include?('/') }

      @options[:only] |= names
    end

    def validate(args)
      if args == ['-'] && !@options[:stdin]
        @options[:stdin] = 'stdin.rb'
        args = []
      end
      @options[:paths] = args
      validate_modes
      raise Error, '--branch requires --commit' if @options[:branch] && !@options[:commit]
      raise Error, '--only cannot restrict verification' if @options[:verify] && @options[:only].any?
      raise Error, '--jobs must be positive' unless @options[:jobs].positive?
      raise Error, 'limits must be positive' unless @options.values_at(:max_passes, :max_attempts).all?(&:positive?)
    end

    def validate_modes
      exclusive = @options.values_at(:commit, :verify, :stdin).compact
      preview = @options.values_at(:preview, :diff, :head).compact
      if exclusive.size > 1 || (exclusive.any? && preview.any?)
        raise Error, 'choose only one of --stdin, --commit, --verify or a preview'
      end

      @options[:range] = @options[:paths].shift if @options[:verify]
      return if @options[:paths].empty? || (exclusive.empty? && !@options[:head])

      raise Error, 'file arguments can only select working files'
    end
  end
end
