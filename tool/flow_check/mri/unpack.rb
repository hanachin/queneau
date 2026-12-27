# frozen_string_literal: true

# Synthetic methods only. Check inputs with and without the shift,
# both with an explicit splat and with a direct array assignment.
module LiveUnpack
  INPUT = [10, nil, false, 12, true, 13, 14, 15].freeze
  CASES = (0..INPUT.size).to_a.product([false, true]).freeze
  ROOT = File.expand_path('..', __dir__).freeze
  PATH = '<queneau-vm-test>'

  def self.layouts
    counts = (0..3).to_a
    counts.product([false, true], counts, [false, true]).reject { |n, rest, m, _| n.zero? && !rest && m.zero? }
  end

  def self.names(lead, rest, post)
    left = Array.new(lead) { |j| "a#{j}" }
    right = Array.new(post) { |j| "b#{j}" }
    left << (rest ? '*middle' : '*') if rest || post.positive?
    [*left, *right]
  end

  def self.methods_to_run
    layouts.each_with_index.to_h do |(n, rest, m, splat), i|
      parts = names(n, rest, m)
      vars = parts.reject { |v| v == '*' }.map { |v| v.delete_prefix('*') }
      lhs = parts.join(', ')
      lhs << ',' if parts.size == 1 && !rest
      name = "expand_#{i}"
      text = <<~RUBY
        def #{name}(args, shift)
          args.shift if shift
          #{lhs} = #{'*' if splat}args
          [#{vars.join(', ')}]
        end
      RUBY
      [name, text]
    end
  end

  def self.token(value)
    case value
    when Array then "[#{value.map { |x| token(x) }.join(',')}]"
    when true then 't'
    when false then 'f'
    when nil then 'n'
    else value.to_s
    end
  end

  def self.run(dir)
    methods = methods_to_run
    code = RubyVM::InstructionSequence.compile_prism(methods.values.join, PATH, PATH, 1, specialized_instruction: false)
    file = File.join(dir, "destructure.#{code.source_hash}")
    File.binwrite(file, code.to_binary)
    puts file
    code.eval
    methods.each_key do |name|
      CASES.each do |size, shift|
        warn "B #{name}"
        result = Object.new.send(name, INPUT.take(size), shift)
        warn "T #{result.map { |x| token(x) }.join(' ')}"
      end
    end
  end

  def self.observe(trace)
    name = pending = row = nil
    trace.lines.each_with_object({}) do |line, calls|
      kind, a, b, *stack = line.split
      case kind
      when 'B'
        name = a
        row = { 'stack' => [] }
      when 'I'
        row['stack'] << [pending, stack] if pending
        pending = b == 'expandarray' ? a.to_i : nil
      when 'T'
        row['values'] = [a, b, *stack].compact
        (calls[name] ||= []) << row
      end
    end
  end

  def self.check(ruby, dir)
    env = { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_UNWIND' => nil, 'RUBYOPT' => nil,
            'QUENEAU_TEST_BRANCH_INTERRUPT' => nil, 'QUENEAU_SNAPSHOT' => nil }
    file, trace, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples', dir)
    abort trace unless status.success?

    actual = observe(trace)
    data, err, status = Open3.capture3('lake', 'env', 'lean', '--run', 'experiments/UnpackCheck.lean', file.chomp,
                                       chdir: ROOT)
    abort "#{err}#{data}" unless status.success?

    compare(actual, JSON.parse(data))
  end

  def self.compare_rows(name, rows, samples)
    abort "missing inputs for #{name}" unless rows.size == CASES.size && samples.size == rows.size

    rows.zip(samples, CASES).sum do |want, got, input|
      abort "#{name} #{input.inspect} want=#{want.inspect}, got=#{got.inspect}" unless want == got

      want.fetch('stack').size
    end
  end

  def self.compare(actual, expected)
    abort 'missing unpack layouts' unless expected.keys.sort == methods_to_run.keys.sort && actual.size == expected.size

    count = expected.sum { |name, rows| compare_rows(name, rows, actual.fetch(name)) }
    runs = layouts.size * CASES.size
    puts "#{runs} live assignments, #{count} expandarray stacks matched across #{layouts.size} layouts"
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV.first == '--samples'
  LiveUnpack.run(ARGV.fetch(1))
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require 'json'
  require 'tmpdir'
  Dir.mktmpdir('queneau-unpack') { |dir| LiveUnpack.check(ARGV.fetch(0), dir) }
end
