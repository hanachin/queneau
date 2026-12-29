# frozen_string_literal: true

require_relative 'pristine'

module CopAudit
  # Only the literal templates below run in MRI. Neither a program from
  # the corpus nor any expression supplied on the command line is evaluated.
  class NumberBoundaries
    OPS = { '==' => 'zero?', '<' => 'negative?', '>' => 'positive?' }.freeze
    VALUES = %w[xs.length xs.size 0 -4 xs.first nil false a].freeze
    INPUTS = [true, false].product([[], [0], [nil], [3]], [nil, 0, 9]).freeze
    # For moves, pass the original inputs to run through both stores.
    # The adjacent case executes the return in run itself. The other
    # extra methods are compiled but not invoked.
    MOVES = <<~RUBY
      def through(xs, gate, a, log)
        saved, value = a, nil
        1.times do
          flag, value = gate, saved
          log << [flag, value]
        end
        run(xs, gate, value, log)
      end
    RUBY
    STORES = MOVES.sub('saved, value = a, nil', 'saved = a; value = nil')
                  .sub('flag, value = gate, saved', 'flag = gate; value = saved')
    PAIRS = {
      'single' => ['', '', []],
      'adjacent' => ['', '', []],
      'moves' => [MOVES, STORES, []],
      'returns' => ["def split(n,r); n,r = r.divmod(n); return n,r; end\n",
                    "def split(n,r); n,r = r.divmod(n); [n,r]; end\n", []],
      'branches' => ["def safe(x); x.run if x; end\n", "def safe(x); x&.run; end\n",
                     %w[non-false:local:x unobserved-branch-polls]]
    }.freeze
    CASES = {
      direct: 'n = V',
      overwrite: 'n = a; n = V',
      fallback: 'n = V; n = xs.length if gate',
      branch: 'n = xs.length; n = V if gate',
      either: 'if gate; n = V; else; n = xs.size; end',
      merge: 'n = (gate ? V : xs.size)',
      optional: 'n = V if gate',
      skipped: 'n = V if gate; return :no unless gate',
      logical: 'n = V; n ||= xs.size',
      second: 'n = xs.length; n &&= V',
      update: 'n = xs.length; 1.times { n = V if gate }',
      nested: 'n = xs.length; [gate].each { |g| [g].each { |v| n = V if v } }',
      shadow: 'n = xs.length; [gate].each { |g; n| n = V if g }',
      partial: 'n = V; return :no if gate',
      case_test: 'case gate; when true; n = V; when false; n = 0; else; n = nil; end',
      pattern: 'n = xs.size; case [V]; in [n]; end',
      assign: 'n = xs.length; n, other = V, xs if gate',
      unwind: 'n = xs.size; begin; raise if gate; rescue; n = V; end',
      ensure: 'n = xs.size; begin; raise if gate; ensure; n = V; end',
      rescued: 'begin; n = V; raise if gate; rescue; n = xs.size; end',
      rescued2: 'begin; raise if gate; n = xs.size; rescue; n = V; end',
      retried: 'n = xs.size; begin; raise if gate; rescue; n = V; gate = false; retry; end',
      loop: 'n = xs.size; while gate; n = V; gate = false; end',
      jump: 'n = xs.size; while gate; break unless a; n = V; break; end',
      flip: 'n = xs.size; while gate; gate = false; next if a; n = V; end',
      entered: 'n = xs.size; for x in [gate]; n = V if x; end',
      block: 'n = V; xs.map { |v| v }',
      kept: 'n = V; log << :ok',
      abort: 'n = V; raise if gate',
      caught: 'n = xs.size; catch(:halt) { n = V; throw :halt if gate }'
    }.freeze

    def initialize(checker)
      @checker = File.realpath(checker)
    end

    def run(with: 'single')
      before, after, extra = PAIRS.fetch(with)
      rules = ['numeric-predicates', *extra]
      Queneau::VerificationPool.open(1, lean: @checker, assume: rules, explain: true) do |pool|
        audit = Assumptions.new(pool, pool, lean: @checker)
        samples(adjacent: with == 'adjacent').each do |(left, right), id|
          pair = SourceBenchmark::Pair.new('case.rb', before + left, after + right, nil)
          proof = audit.decision(pool, pair) { |row| break row }
          raise "incomplete check: #{id}" unless %w[held matched].include?(proof[:status])

          differences = count_differences(left, right, with)
          yield({ id: id, inputs: INPUTS.length, differences: differences, **proof })
          raise "unexpected match: #{id}" if differences.positive? && proof[:status] == 'matched'
        end
      end
    end

    private

    def count_differences(left, right, variant)
      if variant == 'moves'
        original = observe(MOVES + left, :through)
        rewritten = observe(STORES + right, :through)
      else
        original = observe(left, :run)
        rewritten = observe(right, :run)
      end
      original.zip(rewritten).count { |a, b| a != b }
    end

    def samples(adjacent:)
      pairs = {}
      CASES.to_a.product(VALUES, OPS.to_a).each do |(name, shape), value, (op, method)|
        prefix = "def run(xs,gate,a,log); #{shape.gsub('V', value)}; "
        left = "#{prefix}#{'return ' if adjacent}n #{op} 0; end\n"
        right = "#{prefix}n.#{method}; end\n"
        pairs[[left, right]] ||= [name, value, op]
      end
      pairs
    end

    def observe(source, entry)
      scope = Module.new
      scope.module_eval(source)
      receiver = Object.new.extend(scope)
      INPUTS.map do |gate, xs, arg|
        log = []
        [receiver.public_send(entry, xs, gate, arg, log), log]
      rescue StandardError => e
        [e.class.name, e.respond_to?(:name) ? e.name : nil, log]
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  variant = ARGV.fetch(1, 'single')
  unless ARGV.length.between?(1, 2) && CopAudit::NumberBoundaries::PAIRS.key?(variant)
    abort 'Usage: ruby number_boundaries.rb CHECKER [single|adjacent|returns|branches|moves]'
  end
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  CopAudit::NumberBoundaries.new(ARGV.first).run(with: variant) { |row| puts JSON.generate(row) }
end
