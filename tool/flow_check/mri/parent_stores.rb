# frozen_string_literal: true

# A development-only probe. The parent checks the actual bundled source
# before sending it and three fixed variants to separate miniruby processes.
class ParentStores
  PATH = '<queneau-vm-test>'
  LINE = 'canon, sw, cn = k, v, kn'
  READS = ['canon = k', 'sw = v', 'cn = kn'].freeze
  INPUTS = {
    original: '4f78a3f935739433689cd7b71e417338c6d35b611e56499769322d075090e7e0',
    split: '76cba5a147c28cf233e3395457bfe8c6ce4b5728b902b2be7087a7c105210e7e',
    joined: '78838dce7bdba395462a1ae68196fa7e1e48cd1ce6b8ec26396e8bc36b5adae7',
    wrong: 'fff482758191e0e32a08b7eec09c3bac5b6bb5497036fbb6cdcf7d1678dc8591'
  }.freeze

  def self.sources(ruby)
    src = File.binread(File.join(File.dirname(File.realpath(ruby)), 'lib/optparse.rb'))
    split = src.sub(LINE, READS.join("\n              "))
    all = { original: src, split: split, joined: src.sub(LINE, READS.join('; ')),
            wrong: split.sub("              sw = v\n", "              sw = kn\n") }
    abort 'unexpected optparse fixture' unless all.transform_values { |s| Digest::SHA256.hexdigest(s) } == INPUTS

    all
  end

  def self.complete(repeat)
    keys = if repeat
             {}.compare_by_identity.tap { |h| 3.times { |i| h['abc'.dup] = i } }
           else
             { abc: :symbol, 'abc' => :string }
           end
    keys.extend(OptionParser::Completion).complete('ab')
  end

  # No line numbers in this condition. Look for a partly updated parent
  # with the second child slot still live on the selected visit.
  def self.between?(event, target)
    return false unless event.path == PATH && event.method_id == :complete

    b = event.binding
    return false unless b.local_variable_defined?(:v)

    canon, k, sw, v = %i[canon k sw v].map { |name| b.local_variable_get(name) }
    v == [target] && canon.equal?(k) && !sw.equal?(v)
  end

  def self.observe(repeat, mode)
    hits = 0
    trace = TracePoint.new(:line) do |event|
      next unless between?(event, repeat ? 2 : :string)

      hits += 1
      case mode
      when :alter then event.binding.local_variable_set(:v, [:changed])
      when :fail then raise IOError
      when :interrupt then raise Interrupt
      end
    end
    [trace.enable { complete(repeat) }, hits]
  rescue IOError, Interrupt => e
    [e.class, hits]
  end

  def self.sample(dir, variant)
    opts = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    image = RubyVM::InstructionSequence.compile_prism($stdin.read, PATH, PATH, 1, opts)
    path = File.join(dir, "#{variant}.#{image.source_hash}")
    File.binwrite(path, image.to_binary)
    puts path
    image.eval
    warn 'S completion'
    p complete(true)
    warn 'E completion'
    return if variant == 'wrong'

    [false, true].product(%i[read alter fail interrupt]) { |repeat, mode| p observe(repeat, mode) }
  end

  def self.expected(variant)
    return [%w[ab abc]] if variant == :wrong

    repeated = ['ab', 2]
    values = [repeated]
    [['ab', :string], repeated].each do |ordinary|
      if variant == :split
        values.push([ordinary, 1], [['ab', :changed], 1], [IOError, 1], [Interrupt, 1])
      else
        values.concat([[ordinary, 0]] * 4)
      end
    end
    values
  end

  def self.collect(ruby, env, dir, variant, src)
    cmd = [ruby, '--disable-gems', '-r', File.expand_path(__FILE__), '-e', 'ParentStores.sample(*ARGV)', dir,
           variant.to_s]
    out, err, status = Open3.capture3(env, *cmd, stdin_data: src)
    abort err unless status.success?

    path, *results = out.lines(chomp: true)
    abort "#{variant} #{results}" unless results == expected(variant).map(&:inspect)

    rows = err.split("S completion\n").fetch(1).split("E completion\n").first.lines(chomp: true)
    [path, rows]
  end

  def self.fragment(variant, offset)
    parallel = variant == :original
    reads = %w[getlocal_WC_0] * 3
    writes = %w[setlocal_WC_1] * 3
    ops = parallel ? [*reads, 'opt_reverse', *writes] : reads.zip(writes).flatten
    depths = parallel ? [0, 1, 2, 3, 3, 2, 1] : [0, 1, 0, 1, 0, 1]
    fragment = ops.each_with_index.map { |op, i| "I #{offset + (2 * i)} #{op}#{' object' * depths.fetch(i)}" }
    finish = offset + (2 * ops.size)
    fragment.push("I #{finish} putnil", "I #{finish + 1} leave n", 'P', 'K block-leave')
  end

  def self.stacks(rows, variant, offset)
    expected = fragment(variant, offset)
    abort "expected six stores for #{variant}" unless rows.grep(/ setlocal_WC_1 /).size == 6
    abort "unexpected parent stores for #{variant}" unless rows.each_cons(expected.size).count(expected) == 2
  end

  def self.check_lean(paths, offset)
    data, err, status = Open3.capture3('lake', 'env', 'lean', '--run', 'experiments/ParentStores.lean',
                                       offset.to_s, *paths, chdir: File.expand_path('..', __dir__))
    abort "#{err}#{data}" unless status.success? && data.lines.last == "checked assignment windows\n"
    abort data if data.include?('sorryAx')
  end

  def self.check(ruby, dir)
    inputs = sources(ruby)
    [true, false].map do |specialized|
      offset = specialized ? 35 : 39
      env = BranchSamples.environment(0, specialized: specialized, nested: true, jumps: true, handler_jumps: true)
      runs = inputs.to_h do |variant, src|
        path, rows = collect(ruby, env, dir, variant, src)
        stacks(rows, variant, offset)
        [variant, [path, rows.grep(/\A[BKPQ]( |\z)/)]]
      end
      check_lean(runs.fetch_values(:original, :split, :joined, :wrong).map(&:first), offset)
      polls = runs.fetch_values(:original, :split, :joined).map(&:last).uniq
      abort 'different polls' unless polls.one?

      count = polls.first.grep(/\A[BP]\z/).size
      abort "unexpected poll count #{count}" unless count == (specialized ? 28 : 27)

      count
    end
  end
end

if $PROGRAM_NAME == __FILE__
  require 'open3'
  require 'tmpdir'
  require 'digest/sha2'
  require_relative 'branch_samples'
  counts = Dir.mktmpdir('parent-stores') { |dir| ParentStores.check(ARGV.fetch(0), dir) }
  puts "optparse parent writes, #{counts.join('/')} checks, line hooks and a wrong source"
end
