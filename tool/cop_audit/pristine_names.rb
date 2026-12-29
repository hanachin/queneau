# frozen_string_literal: true

require_relative 'distribution_tests'

module CopAudit
  # The same name can reach different values. Run each observation in a
  # new VM with a hash-pinned distribution or its single RuboCop change.
  class PristineNames
    NUMBER = %w[numeric-predicates number:i].freeze
    TEXT = %w[string-concatenation utf8:last_match].freeze
    NUMERIC = 'Style/NumericPredicate'
    CONCAT = 'Style/StringConcatenation'
    OPEN = 'lib/open3.rb'
    PRINT = 'lib/pp.rb'
    IP = 'lib/ipaddr.rb'
    TARGET = 'block-number:lib/open3.rb:pipeline_run:cmds.each_with_index:2:i'
    PIPE = <<~RUBY
      require File.realpath(ARGV.first)
      # Stop at the call boundary. Do not create a child process.
      def Open3.spawn(*cmd, options)
        throw :observed, [cmd, options.fetch(:in)]
      end
      puts JSON.generate(catch(:observed) { Open3.send(:pipeline_run, ['test'], { in: :marker }, [], []) })
    RUBY
    INDEX = <<~RUBY
      require File.realpath(ARGV.first)
      match = /a/.match('a')
      index = Object.new
      def index.to_int = 0
      def index.pretty_print(q) = q.text('index')
      output = +''
      q = PP.new(output)
      q.define_singleton_method(:seplist) { |*_, &block| block.call(index) }
      normal = PP.pp(match, +'')
      begin
        q.guard_inspect_key { match.pretty_print(q) }
        q.flush
        puts JSON.generate([normal, output])
      rescue NoMethodError => e
        puts JSON.generate([normal, [e.class, e.name, e.receiver.equal?(index)]])
      end
    RUBY
    ENCODINGS = %w[UTF-8 ASCII-8BIT US-ASCII].freeze
    INPUTS = [['left', '0:0:0:0:0:ffff:127.0.0.1', '0:0:0:0:0:ffff::'],
              ['right', '::ffff:127.0.0.1', 'ffff:0:0']].freeze
    IPADDR = <<~RUBY
      path, name, addr = ARGV
      require path
      at = File.readlines(path).index { |line| line.include?(' = left.split(') } + 1
      puts JSON.generate([addr, addr.b, addr.encode('US-ASCII')].map do |input|
        reads = []
        trace = TracePoint.new(:line) do |t|
          next unless t.path == path && t.lineno == at && t.method_id == :in6_addr
          value = t.binding.local_variable_get(name.to_sym)
          reads << [value, value.encoding.name]
        end
        result = trace.enable { IPAddr.new(input).to_s }
        raise 'missed or ambiguous read' unless reads.size == 1
        [input.encoding.name, *reads.first, result]
      end)
    RUBY

    def initialize(project)
      @project = project
    end

    def run
      @project.worktree do
        blocks
        block_scope
        encoding([867, 877], false)
        @project.rubocop('-a', IP)
        encoding([845, 856], true)
      end
    end

    private

    def block_scope
      inputs = [OPEN, PRINT]
      checks = [[NUMBER.take(1), []], [NUMBER, inputs], [[NUMBER.first, TARGET], [OPEN]]]
      checks.each do |args, expected|
        first = first_pass(args, inputs)
        raise 'expected both block arguments' unless first.map { |row| row[:path] }.sort == inputs

        matched = first.select { |row| row.fetch(:status) == 'matched' }
        raise 'wrong scope' unless matched.map { |row| row[:path] }.sort == expected

        matched.each { |row| check_scope(row, args) }
      end
    end

    def first_pass(args, inputs)
      rows = @project.queneau(true, '--preview', '--explain', '-j2', '--only', NUMERIC,
                              "--assume=#{args.join(',')}", *inputs)
      rows.select { |row| row[:event] == 'decision' && row[:pass] == 1 }
    end

    def check_scope(row, args)
      proof = row.fetch(:explanation).first.fetch(:proof)
      raise 'incorrect declarations' unless proof.fetch(:assume) == args
      return if args == NUMBER

      site = proof.fetch(:sites).first
      raise 'wrong block' unless site.values_at(:record, :requires) == [22, args]

      scope = site.fetch(:block_number)
      expected = [OPEN, 'pipeline_run', 15, 'cmds', 'each_with_index', [54, 54], 1, 'i', 2, [47, 47]]
      keys = %i[path method parent receiver selector call_pc argument name slot read_pc]
      raise 'wrong operands' unless scope.fetch_values(*keys) == expected
    end

    def corrections(path, cop, lines)
      rows = InitialOffenses.new(only: [cop]).enum_for(:each_source, path, File.read(path))
      edits = rows.select { |row| lines.include?(row.fetch(:location).first) && !row.fetch(:safe) }
      raise "changed inputs: #{path}" unless edits.map { |row| row[:location].first } == lines

      edits
    end

    def decisions(row, laws, allowed)
      pair = SourceBenchmark::Pair.new(row.fetch(:path), *row.fetch(:versions), false)
      [[], laws.take(1), laws].map do |args|
        Queneau::VerificationPool.open(1, lean: @project.checker, assume: args, explain: true) do |pool|
          check = Assumptions.new(pool, pool, lean: true)
          step = check.decision(pool, pair) { |result| break result }
          if allowed && args == laws
            raise row[:id] unless step[:status] == 'matched' && step.dig(:proof, :assume) == laws
          else
            raise row[:id] unless step[:status] == 'held'
          end
          step
        end
      end
    end

    def observe(path, source, probe, *)
      original = File.read(path)
      File.write(path, source)
      output, error, status = Open3.capture3(DistributionTests::ENVIRONMENT, RbConfig.ruby, '--disable-gems',
                                             '-Ilib', '-rjson', '-e', probe, File.realpath(path), *)
      raise error unless status.success? && error.empty?

      JSON.parse(output)
    ensure
      File.write(path, original)
    end

    def blocks
      normal = "#<MatchData \"a\">\n"
      check_block(corrections(OPEN, NUMERIC, [1365]).first, PIPE, [1, 2], [[['test'], 'marker']] * 2)
      check_block(corrections(PRINT, NUMERIC, [648]).first, INDEX, [0, 0],
                  [[normal, '#<MatchData index:"a">'], [normal, ['NoMethodError', 'zero?', true]]])
    end

    def check_block(row, probe, formal, expected)
      steps = decisions(row, NUMBER, true)
      source = steps.last.fetch(:proof).fetch(:sites).first.fetch('numeric_source')
      raise row[:id] unless source.values_at('via', 'argument', 'slot') == ['formal', *formal]

      results = row[:versions].map { |text| observe(row[:path], text, probe) }
      raise row[:id] unless results == expected

      puts JSON.generate(row.except(:versions).merge(steps: steps, outcomes: results))
    end

    def encoding(lines, corrected)
      corrections(IP, CONCAT, lines).zip(INPUTS) do |row, (name, input, value)|
        steps = decisions(row, TEXT, corrected)
        results = row[:versions].map { |text| observe(IP, text, IPADDR, name, input) }
        results.each_with_index do |reads, side|
          expected = ENCODINGS.map { |enc| [enc, value, side.zero? ? enc : 'UTF-8', '::ffff:127.0.0.1'] }
          raise row[:id] unless reads == expected
        end
        puts JSON.generate(row.except(:versions).merge(post_a: corrected, steps: steps, outcomes: results))
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby pristine_names.rb MRI_SOURCE CHECKER' unless ARGV.size == 2
  $VERBOSE = nil
  CopAudit::PristineNames.new(CopAudit::Pristine.new(*ARGV)).run
end
