# frozen_string_literal: true

require_relative 'distribution_tests'
require_relative 'guarded_number_probes'

module CopAudit
  # Run each example in a fresh VM, including when a premise is deliberately violated.
  module NumberProbes
    TIME = <<~RUBY
      # MRI normally uses a native method. Select the distribution's
      # fallback in this child only, and verify that it actually ran.
      Time.send(:remove_method, :xmlschema) if Time.method_defined?(:xmlschema)
      path = File.realpath(ARGV.first)
      require path
      raise 'expected the Ruby fallback' unless Time.instance_method(:xmlschema).source_location == [path, 770]
      t = Time.utc(2025, 1, 2, 3, 4, 5, 123456)
      result = [t.xmlschema, t.xmlschema(3), t.xmlschema(-1)]
      value = Object.new
      def value.to_i = self
      def value.>(_x) = false
      hook = TracePoint.new(:line) do |event|
        next unless event.path == path && event.lineno == 773
        event.binding.local_variable_set(:fraction_digits, value)
      end
      [-> { t.xmlschema(value) }, -> { hook.enable { t.xmlschema(3) } }].each do |run|
        result << run.call
      rescue NoMethodError => e
        result << e.name
      end
      puts JSON.generate(result)
    RUBY
    STRUCT = <<~RUBY
      require File.realpath(ARGV.first)
      row = OpenStruct.new
      row.amount = 12
      result = [row.amount, row.unknown]
      begin
        row.missing(1)
      rescue NoMethodError => e
        result << e.name
      end
      puts JSON.generate(result)
    RUBY
    POWER = <<~RUBY
      require 'rubygems'
      gem 'bigdecimal', '4.1.3'
      path = File.realpath(ARGV.first)
      require path
      raise unless BigDecimal::VERSION == '4.1.3' && BigDecimal.instance_method(:power).source_location == [path, 147]
      seen = []
      lines = TracePoint.new(:line) do |event|
        seen << event.binding.local_variable_get(:int_part) if event.path == path && event.lineno == 203
      end
      x = BigDecimal('2')
      powers = lines.enable { [-3, 0, 3].map { |n| x.power(n).to_s('F') } }
      raise seen.inspect unless seen == [-3, 3]
      class Other
        def <(_other) = false
        def allbits?(n) = 1.allbits?(n)
        def coerce(other) = [other, 1]
      end
      BigDecimal.prepend(Module.new do
        def to_i = Other.new
      end)
      begin
        powers << x.power(1).to_s('F')
      rescue NoMethodError => e
        powers << e.name
      end
      puts JSON.generate(powers)
    RUBY
  end

  # The two classes share a file and a local name. Check their inputs
  # separately so a new assumption cannot go unnoticed.
  module MatrixNumberProbes
    MATRIX = <<~RUBY
      path = File.realpath(ARGV.first)
      require path
      result = [Matrix.diagonal.to_a, Matrix.diagonal(2,-3).to_a, Matrix[[1]].normal?]
      class Cell
        def conj = self
        def *(_x) = self
        def -(_x) = self
        def coerce(_x) = [self, self]
        def +(_x) = Object.new
      end
      begin
        result << Matrix[[Cell.new]].normal?
      rescue NoMethodError => e
        result << e.name
      end
      hook = TracePoint.new(:line) do |event|
        next unless event.path == path && event.lineno == 145
        event.binding.local_variable_set(:size, nil)
      end
      begin
        result << hook.enable { Matrix.diagonal.to_a }
      rescue TypeError, NoMethodError => e
        result << e.class.name
      end
      puts JSON.generate(result)
    RUBY
    VECTOR = <<~RUBY
      path = File.realpath(ARGV.first)
      require path
      raise path unless Vector.method(:zero).source_location == [path, 2013]
      class Count
        include Comparable
        def initialize(n)
          @n = n
        end
        def <=>(other) = @n <=> other
        def to_int = @n
      end
      results = [0, 2, -1, Count.new(2), Count.new(-1), nil].map do |size|
        Vector.zero(size).to_a
      rescue ArgumentError
        'invalid'
      rescue NoMethodError => e
        raise unless e.receiver.equal?(size)
        [e.class.name, e.name]
      end
      puts JSON.generate(results)
    RUBY

    private

    # Matrix.diagonal reads a local initialized from an array. Another
    # class in the same file takes a formal argument with the same name.
    def vector(path)
      normal = [[], [0, 0], 'invalid']
      missing = %w[NoMethodError negative?]
      before = [*normal, [0, 0], 'invalid', %w[NoMethodError <]]
      after = [*normal, missing, missing, missing]
      check(path, 2014, VECTOR, [before, after]) { |file, pair| file_size(file, pair, 'formal') }
    end

    def file_size(path, versions, via)
      policy = ["file-number:#{path}:size"]
      step = compare(path, versions, policy)
      raise path unless step.fetch(:status) == 'matched' && step.dig(:proof, :assume) == policy

      site = step.dig(:proof, :sites, 0)
      raise path unless site.fetch('subject') == 'size' && site.fetch('requires') == policy &&
                        site.dig('numeric_source', 'via') == via

      step
    end
  end

  # Run only the pinned files, one RuboCop correction at a time. The
  # deliberate failures in these examples are outside the numeric laws.
  class NumberObservations
    include NumberProbes
    include MatrixNumberProbes
    include GuardedNumberProbes

    COP = 'Style/NumericPredicate'
    POLICY = ['numeric-predicates'].freeze
    GEM_FILES = {
      'bigdecimal-4.1.3/lib/bigdecimal.rb' => '417dc85230e127f349452d9f7bc294b79f3abe8da7f15d54fe1ff0659aca25ca',
      'matrix-0.4.3/lib/matrix.rb' => '4edcd8831cd9e59e97df4d6d42e05e41924f93952659bca1f892916e135c9f01',
      'matrix-0.4.3/lib/matrix/version.rb' => '9031e340eda3928a99498588345810108e95a52b3556878974c6396dda52d019',
      'ostruct-0.6.3/lib/ostruct.rb' => '28b77ed37dc32a7a1e4343d38ad77fdf50b9756205c1e202e8147e9d86590b1b'
    }.freeze

    def initialize(project)
      @project = project
    end

    def run(roots = nil)
      @project.worktree do
        plain = '2025-01-02T03:04:05Z'
        times = [plain, '2025-01-02T03:04:05.123Z', plain]
        check('lib/time.rb', 773, TIME, [[*times, plain, plain], [*times, 'positive?', 'positive?']], 'to_i')
        guarded
        next unless roots

        copy_gems(roots)
        rows = [[], [[2, 0], [0, -3]], true]
        before = [*rows, false, 'TypeError']
        path = 'matrix-0.4.3/lib/matrix.rb'
        check(path, 145, MATRIX, [before, [*rows, false, 'NoMethodError']], 'size') do |file, pair|
          file_size(file, pair, 'assigned')
        end
        vector(path)
        check(path, 882, MATRIX, [before, [*rows, 'zero?', 'TypeError']])
        check('ostruct-0.6.3/lib/ostruct.rb', 284, STRUCT, [[12, nil, 'missing']] * 2, 'length')
        powers = %w[0.125 1.0 8.0]
        check('bigdecimal-4.1.3/lib/bigdecimal.rb', 203, POWER, [[*powers, '2.0'], [*powers, 'negative?']], 'to_i')
      end
    end

    private

    def guarded
      attempts = [[false, true]] * 5
      after = [*attempts, %w[zero? zero?], %w[zero? zero?]]
      before = [*attempts, [false, true], %w[TypeError TypeError]]
      check('lib/fileutils.rb', 2081, FILEUTILS, [before, after]) { |path, pair| declared(path, pair, 's') }
      count = { 'Integer' => 128, 'Rational' => 128 }
      stamp = ['-11/10', 32_400]
      other = [true, ['-11/10', -18_000]]
      before = [count, [true, stamp], [true, stamp], [false, stamp], other]
      after = [count, [true, stamp], [true, 'negative?'], [false, 'negative?'], other]
      check('lib/time.rb', 471, STRPTIME, [before, after]) { |path, pair| declared(path, pair, 'seconds') }
    end

    def copy_gems(roots, files = GEM_FILES)
      paths = File.readlines(roots, chomp: true)
      files.each do |path, expected|
        root, file = path.split('/lib/')
        directory = paths.fetch(paths.index { |item| item.end_with?("/#{root}/lib") })
        data = File.binread(File.join(directory, file))
        raise path unless Digest::SHA256.hexdigest(data) == expected

        FileUtils.mkdir_p(File.dirname(path))
        File.binwrite(path, data)
      end
    end

    def correction(path, line)
      input = InitialOffenses.new(only: [COP]).enum_for(:each_source, path, File.read(path))
      rows = input.select { |r| r[:location].first == line && !r[:safe] }
      raise path unless rows.one?

      rows.first
    end

    def check(path, line, probe, expected, producer = nil)
      row = correction(path, line)
      versions = row.fetch(:versions)
      step = compare(path, versions)
      expect(path, step, producer)
      results = versions.map { |src| observe(path, src, probe) }
      raise "#{path}: #{results}" unless results == expected

      report = row.except(:versions).merge(step: step, results: results)
      report[:declared] = yield(path, versions) if block_given?
      puts JSON.generate(report)
    end

    def declared(path, versions, local)
      policy = [*POLICY, "number:#{local}"]
      step = compare(path, versions, policy)
      raise path unless step.fetch(:status) == 'matched' && step.dig(:proof, :assume) == policy

      source = step.dig(:proof, :sites, 0, 'numeric_source')
      raise path unless source.fetch('via') == 'guarded' && source.fetch('stores').one?

      step
    end

    def expect(path, step, producer)
      if producer
        site = step.dig(:proof, :sites, 0, 'assigned_number')
        subjects = site.fetch('stores').map { |store| store.fetch('subject') }
        raise path unless step.dig(:proof, :assume) == POLICY && subjects == [producer]
      else
        raise path unless step.values_at(:status, :reason) == %w[held ISeq]
      end
    end

    def compare(path, versions, policy = POLICY)
      pair = SourceBenchmark::Pair.new(path, *versions, false)
      Queneau::VerificationPool.open(1, lean: @project.checker, assume: policy, explain: true) do |pool|
        Assumptions.new(pool, pool, lean: true).decision(pool, pair) { |step| break step }
      end
    end

    def observe(path, text, probe)
      original = File.binread(path)
      File.write(path, text)
      env = DistributionTests::ENVIRONMENT.merge('BUNDLER_SETUP' => nil)
      output, error, status = Open3.capture3(env, RbConfig.ruby, '--disable-gems',
                                             '-rjson', '-e', probe, File.realpath(path))
      raise error unless status.success? && error.empty?

      JSON.parse(output)
    ensure
      File.binwrite(path, original)
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby number_observations.rb MRI_SOURCE CHECKER [GEM_ROOTS]' unless (2..3).cover?(ARGV.size)
  $VERBOSE = nil
  CopAudit::NumberObservations.new(CopAudit::Pristine.new(*ARGV.take(2))).run(ARGV[2])
end
