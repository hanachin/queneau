# frozen_string_literal: true

require_relative 'distribution_tests'

module CopAudit
  # Run only the pinned files, one RuboCop correction at a time. The
  # deliberate failures in these examples are outside the numeric laws.
  class NumberObservations
    COP = 'Style/NumericPredicate'
    POLICY = ['numeric-predicates'].freeze
    GEM_FILES = {
      'matrix-0.4.3/lib/matrix.rb' => '4edcd8831cd9e59e97df4d6d42e05e41924f93952659bca1f892916e135c9f01',
      'matrix-0.4.3/lib/matrix/version.rb' => '9031e340eda3928a99498588345810108e95a52b3556878974c6396dda52d019',
      'ostruct-0.6.3/lib/ostruct.rb' => '28b77ed37dc32a7a1e4343d38ad77fdf50b9756205c1e202e8147e9d86590b1b'
    }.freeze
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

    def initialize(project)
      @project = project
    end

    def run(roots = nil)
      @project.worktree do
        plain = '2025-01-02T03:04:05Z'
        times = [plain, '2025-01-02T03:04:05.123Z', plain]
        check('lib/time.rb', 773, TIME, [[*times, plain, plain], [*times, 'positive?', 'positive?']], 'to_i')
        next unless roots

        copy_gems(roots)
        rows = [[], [[2, 0], [0, -3]], true]
        before = [*rows, false, 'TypeError']
        path = 'matrix-0.4.3/lib/matrix.rb'
        check(path, 145, MATRIX, [before, [*rows, false, 'NoMethodError']], 'size')
        check(path, 882, MATRIX, [before, [*rows, 'zero?', 'TypeError']], nil)
        check('ostruct-0.6.3/lib/ostruct.rb', 284, STRUCT, [[12, nil, 'missing']] * 2, 'length')
      end
    end

    private

    def copy_gems(roots)
      paths = File.readlines(roots, chomp: true)
      GEM_FILES.each do |path, expected|
        root, file = path.split('/lib/')
        directory = paths.fetch(paths.index { |item| item.end_with?("/#{root}/lib") })
        data = File.binread(File.join(directory, file))
        raise path unless Digest::SHA256.hexdigest(data) == expected

        FileUtils.mkdir_p(File.dirname(path))
        File.binwrite(path, data)
      end
    end

    def check(path, line, probe, expected, producer)
      input = InitialOffenses.new(only: [COP]).enum_for(:each_source, path, File.read(path))
      rows = input.select { |r| r[:location].first == line && !r[:safe] }
      raise path unless rows.one?

      row = rows.first
      step = compare(path, row.fetch(:versions))
      expect(path, step, producer)
      results = row[:versions].map { |src| observe(path, src, probe) }
      raise "#{path}: #{results}" unless results == expected

      puts JSON.generate(row.except(:versions).merge(step: step, results: results))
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

    def compare(path, versions)
      pair = SourceBenchmark::Pair.new(path, *versions, false)
      Queneau::VerificationPool.open(1, lean: @project.checker, assume: POLICY, explain: true) do |pool|
        Assumptions.new(pool, pool, lean: true).decision(pool, pair) { |step| break step }
      end
    end

    def observe(path, text, probe)
      original = File.binread(path)
      File.write(path, text)
      output, error, status = Open3.capture3(DistributionTests::ENVIRONMENT, RbConfig.ruby, '--disable-gems',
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
