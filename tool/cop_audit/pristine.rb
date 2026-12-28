# frozen_string_literal: true

require 'digest/sha2'
require 'fileutils'
require 'open3'
require 'tmpdir'
require_relative 'initial_offenses'
require_relative 'assumptions'

module CopAudit
  # Keep the inputs to the distribution tests separate from the post -a
  # histories. Only copies of this fixed set of Ruby files are executed.
  class Pristine
    CONFIG = "AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n"
    LIBRARY = '2caab35773496a1efdbea38d0b937d018ab297432d3a8698fdf094ac983380b7'
    CLI = File.expand_path('../../exe/queneau', __dir__)
    LEAN = '--sources=iseq,flow,guards'
    LIBS = %w[optparse ipaddr prettyprint pp].freeze

    attr_reader :mri, :checker, :files

    def self.fingerprint(files)
      Digest::SHA256.hexdigest(JSON.generate(files.to_h { |path, text| [path, Digest::SHA256.hexdigest(text)] }))
    end

    def initialize(mri, checker)
      @mri = File.realpath(mri)
      @checker = File.realpath(checker)
      @files = Dir.glob('lib/*.rb', base: @mri).sort.to_h { |path| [path, File.read(File.join(@mri, path)).freeze] }
      raise 'expected MRI 4.1.0preview2 lib/*.rb' unless @files.size == 35 && Pristine.fingerprint(@files) == LIBRARY
      raise 'expected RuboCop 1.93.0' unless RuboCop::Version::STRING == '1.93.0'

      Queneau::Bytecode.check!(parsers: [:prism], flow: true)
    end

    def worktree(files = @files)
      Dir.mktmpdir('queneau-pristine-') do |dir|
        Dir.chdir(dir) do
          Dir.mkdir('lib')
          files.each { |path, text| File.write(path, text) }
          File.write('.rubocop.yml', CONFIG)
          yield
        end
      end
    end

    def rubocop(mode, *args, iterations: false)
      preload = iterations ? ['-r', File.expand_path('pristine_iterations.rb', __dir__)] : []
      command = [RbConfig.ruby, *preload, Gem.bin_path('rubocop', 'rubocop'), mode, '--cache', 'false',
                 '--no-server', '--no-parallel', '--format', 'json', *args]
      output, errors, status = Open3.capture3(*command)
      raise "RuboCop #{status}: #{errors}" unless [0, 1].include?(status.exitstatus) && errors.empty?

      JSON.parse(output, symbolize_names: true).fetch(:files).to_h do |file|
        [file.fetch(:path), file.fetch(:offenses)]
      end
    end

    def queneau(lean, *)
      flags = lean ? ["--lean=#{@checker}", LEAN] : []
      output, errors, status = Open3.capture3(RbConfig.ruby, CLI, *flags, *)
      raise "Queneau #{status}: #{errors}" unless status.success?

      rows = output.each_line.map { |line| JSON.parse(line, symbolize_names: true) }
      raise 'missing Queneau completion' unless rows.last.fetch(:event) == 'complete'

      rows
    end

    # A single undecorated verdict per policy. Assumptions#compare would
    # run an extra pass with declarations, so only call its decision method.
    def comparisons
      Queneau::VerificationPool.open(1, explain: true) do |plain|
        Queneau::VerificationPool.open(1, lean: @checker, explain: true) do |lean|
          yield Comparison.new(plain, lean)
        end
      end
    end

    # Check the same byte strings under the two CLI policies, once each.
    class Comparison
      def initialize(plain, lean)
        @checks = { default: [plain, Assumptions.new(plain, plain, lean: false)],
                    lean: [lean, Assumptions.new(lean, lean, lean: true)] }
      end

      def call(path, before, after)
        pair = SourceBenchmark::Pair.new(path, before, after, nil)
        @checks.transform_values do |pool, audit|
          audit.decision(pool, pair) { |step| break step }
        end
      end
    end
  end
end
