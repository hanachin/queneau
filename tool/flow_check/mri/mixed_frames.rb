# frozen_string_literal: true

require_relative 'mixed_frame_fixture'

# Verify the instructions and each routed effect on the instrumented VM.
class MixedFrames
  def self.collect(ruby, point, specialized)
    env = BranchSamples.environment(0, jumps: true, specialized: specialized, handler_jumps: true, nested: true)
                       .merge('QUENEAU_TEST_UNWIND' => point, 'QUENEAU_TEST_SECOND' => nil)
    Dir.mktmpdir do |dir|
      files, trace, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples', dir)
      abort trace unless status.success?

      verify(files.lines(chomp: true), trace) if point == 'normal' && !specialized
      ComposedCalls.observations(trace)
    end
  end

  # Check the actual compiled images and both dynamic invocations.
  # The retained store sees 17, then 19 after the callback changes rest.
  def self.moves(files)
    answer = NumberInputs.inspect_pair(files, LAWS, mode: 1_073_741_824)
    sites = answer.fetch('sites')
    abort answer.inspect unless answer['changed'] == 4 && sites.map { |site| site.fetch('record') }.uniq.size == 4
    abort answer.inspect unless sites.map { |site| site.fetch('requires') } == [[LAWS.first], [LAWS.last], [], []]

    number, output, clear, move = sites
    abort 'lost contract' unless number.dig('assigned_number', 'immediate') && output['rule'] == 4_194_304
    same_parent(clear, move)
    [clear, move]
  end

  def self.same_parent(clear, move)
    abort 'wrong producer' unless clear['producer'] == 'putnil' && move['producer'] == 'getlocal_WC_1'
    abort 'wrong owner' unless move['parent'] == clear['record'] && move.dig('nextWrite', 'record') == clear['record']
  end

  def self.verify(files, trace)
    clear, move = moves(files)
    %w[before after].each_with_index do |name, side|
      lines = trace.split("S #{side} update\n").fetch(1).split(/^R /).first.lines(chomp: true)
      verify_ops(lines, clear.fetch("#{name}Ops"), ['n'], clear.fetch(name).last, 'setglobal')
      verify_ops(lines, move.fetch("#{name}Ops"), %w[17 19],
                 move.dig('nextWrite', "pc#{name.capitalize}"), 'setlocal_WC_1')
    end
  end

  def self.verify_ops(lines, ops, values, offset, name)
    expected = ops.map { |op| ['I', op.fetch('pc').to_s, op.fetch('op')] }
    got = lines.each_cons(ops.size + 1).filter_map do |window|
      *before, store = window
      next unless before.map { |line| line.split.take(3) } == expected

      prefix = "I #{offset} #{name} "
      abort "missed #{name}" unless store.start_with?(prefix)
      store.delete_prefix(prefix)
    end
    abort "wrong #{name} inputs: #{got.inspect}" unless got == values
  end

  FIRST = [[:clear, 23, nil], 1, [true, 17, true]].freeze
  SECOND = [*FIRST, 2].freeze

  def self.normal(rows)
    expected = { normal: [17, [*SECOND, [false, 17, true], :ensure]],
                 update: [19, [*SECOND, [false, 19, true], :ensure]],
                 failure: ['ArgumentError', [*SECOND, :ensure]],
                 retry: [17,
                         [*SECOND, :retry, [:clear, nil, nil], 3, [true, 17, true], 4, [false, 17, true], :ensure]] }
    expected.each do |kind, result|
      abort "wrong #{kind}" unless rows.fetch([0, kind]).last == "R #{result.inspect}"
    end
    # Each explicit premise is broken on only the second iteration.
    BROKEN.each do |kind|
      abort "wrong original #{kind}" unless rows.fetch([0, kind]).last == "R #{expected[:normal].inspect}"
    end
    bad = ['NoMethodError', [*SECOND, :ensure]]
    abort 'missed non-numeric length' unless rows.fetch([1, :bad_number]).last == "R #{bad.inspect}"
    other = [17, [*SECOND, [false, 17, false], :ensure]]
    abort 'missed changed alias' unless rows.fetch([1, :bad_alias]).last == "R #{other.inspect}"
  end

  def self.interrupted(rows, point)
    kind, effects = case point
                    when 'method-leave' then [:normal, FIRST.take(2)]
                    when 'block-leave' then [:normal, FIRST]
                    else [:failure, SECOND]
                    end
    want = ['Interrupt', [*effects, :ensure]]
    abort "missed interrupt at #{point}" unless rows.fetch([0, kind]).last == "R #{want.inspect}"
  end

  def self.check(ruby)
    POINTS.product([false, true]).sum do |point, specialized|
      rows = collect(ruby, point, specialized)
      CASES.each do |kind|
        l, r = [0, 1].map { |side| rows.fetch([side, kind]) }
        abort "#{kind} at #{point}: #{l.inspect} #{r.inspect}" unless l == r && l.last.start_with?('R ')
      end
      point == 'normal' ? normal(rows) : interrupted(rows, point)
      CASES.length
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV.first == '--samples'
  MixedFrames.samples(ARGV.fetch(1))
elsif $PROGRAM_NAME == __FILE__
  require_relative 'number_inputs'
  require_relative 'branch_samples'
  require_relative 'composed_calls'
  puts "#{MixedFrames.check(ARGV.fetch(0))} paired runs with local moves, parent writes, calls and polls"
end
