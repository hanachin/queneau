# frozen_string_literal: true

require_relative 'distribution_tests'

module CopAudit
  # Start each observation in a clean interpreter with the complete
  # packaged file or one correction generated from that exact file.
  class PristineFileutils
    PATH = 'lib/fileutils.rb'
    COP = 'Style/SafeNavigation'
    METHODS = %w[file? directory? symlink? chardev? blockdev? socket? pipe?].freeze
    LINES = (2144..2174).step(5).to_a.zip(METHODS).to_h.merge(2206 => 'stat!').freeze
    LAW = 'non-false:lstat!'
    REPEAT = 'unobserved-repeat:lstat!'
    PROBE = <<~'RUBY'
      path, method = ARGV
      load path
      raise 'wrong source' unless File.realpath(FileUtils::Entry_.instance_method(method).source_location.first) == path
      stat = File.stat(path)
      %w[normal missing value nil false exception second_nil].each do |input|
        count = 0
        entry = FileUtils::Entry_.new(input == 'missing' ? "#{path}.absent" : path)
        unless %w[normal missing].include?(input)
          entry.define_singleton_method(:lstat!) do
            count += 1
            case input
            when 'nil' then nil
            when 'false' then false
            when 'exception' then raise ArgumentError
            when 'second_nil' then count == 2 ? nil : stat
            else stat
            end
          end
        end
        value = entry.public_send(method)
        raise 'different result object' if input == 'value' && method == 'stat!' && !value.equal?(stat)
        value = value.class.name if value.is_a?(File::Stat)
        puts [input, value.nil? ? 'nil' : value, count].join(' ')
      rescue NoMethodError => e
        puts [input, "missing.#{e.name}", count].join(' ')
      rescue ArgumentError
        puts [input, 'raised', count].join(' ')
      end
    RUBY

    def initialize(project)
      @project = project
      @source = @project.files.fetch(PATH)
    end

    def run
      @project.worktree do
        rows = corrections
        tried = [[], [LAW], [REPEAT], [LAW, REPEAT]].map { |laws| decisions(rows, laws) }
        rows.each_with_index do |row, index|
          check(row, tried.map { |result| result.fetch(index) })
        end
      end
    end

    private

    def corrections
      rows = InitialOffenses.new(only: [COP]).enum_for(:each_source, PATH, @source)
      edits = rows.select { |row| LINES.key?(row.fetch(:location).first) && !row.fetch(:safe) }
      raise 'changed inputs' unless edits.map { |row| row[:location].first } == LINES.keys

      edits
    end

    def decisions(rows, laws)
      Queneau::VerificationPool.open(1, lean: @project.checker, assume: laws, explain: true) do |pool|
        comparison = Assumptions.new(pool, pool, lean: true)
        rows.map do |row|
          pair = SourceBenchmark::Pair.new(PATH, *row.fetch(:versions), false)
          comparison.decision(pool, pair) { |step| break step }
        end
      end
    end

    def observe(method, source)
      File.write(PATH, source)
      output, error, status = Open3.capture3(DistributionTests::ENVIRONMENT, RbConfig.ruby, '--disable-gems',
                                             '-e', PROBE, File.realpath(PATH), method)
      raise error unless status.success? && error.empty?

      output.lines.to_h do |line|
        name, result, count = line.split
        [name, [result, Integer(count)]]
      end
    ensure
      File.write(PATH, @source)
    end

    def check(row, steps)
      method = LINES.fetch(row.fetch(:location).first)
      results = row.fetch(:versions).map { |source| observe(method, source) }
      if method == 'stat!'
        repeated(steps, *results)
      else
        evidence(method, steps)
        predicate(method, *results)
      end
      puts JSON.generate(row.except(:versions).merge(method: method, steps: steps, outcomes: results))
    end

    def evidence(method, steps)
      raise method unless steps.map { |step| step[:status] } == %w[held matched held matched]
      raise method unless [steps[1], steps[3]].all? { |step| step.dig(:proof, :assume) == [LAW] }
      raise method unless [steps[1], steps[3]].all? { |step| step[:matched_by] == 'prism_return_guards' }
    end

    def predicate(method, before, after)
      raise method unless before.except('false') == after.except('false')
      raise method unless before.fetch('false') == ['false', 1] && after.fetch('false') == ["missing.#{method}", 1]
      raise method unless before.fetch('nil') == ['nil', 1] && before.fetch('exception') == ['raised', 1]
      raise method unless before.fetch('missing') == ['nil', 0] && before.fetch('value').last == 1
    end

    def repeated(steps, before, after)
      raise 'unexpected stat! acceptance' unless steps.all? { |step| step[:status] == 'held' }

      expected = [['File::Stat', 3], ['File::Stat', 2]]
      raise 'stat! result' unless [before.fetch('value'), after.fetch('value')] == expected
      raise 'lost exception' unless before.fetch('second_nil') == ['missing.symlink?', 2]
      raise 'changed repeated call' unless after.fetch('second_nil') == ['nil', 2]
      raise 'nil path' unless [before, after].all? { |row| row.fetch('nil') == ['nil', 2] }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby pristine_fileutils.rb MRI_SOURCE CHECKER' unless ARGV.size == 2
  $VERBOSE = nil
  CopAudit::PristineFileutils.new(CopAudit::Pristine.new(*ARGV)).run
end
