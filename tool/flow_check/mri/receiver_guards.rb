# frozen_string_literal: true

require_relative 'nested'
require_relative 'receiver_fixtures'

# Compare the images compiled and executed by this miniruby. Drop just
# the two fall-through guard instructions, after checking their inputs.
# Compare every child PC, handler, local, poll, exception and effect.
class LiveReceiverGuards < LiveNested
  FIXTURES = 'receiver_fixtures.rb'
  DRIVER = File.expand_path('../.lake/build/bin/flow-check', __dir__)
  INJECT = %w[none gate-1 gate-2 gate-3 block-leave block-leave-2 block-pop method-leave method-pop
              rescue-pop rescue-pop-2 ensure-pop rescue-skip rescue-miss].freeze
  KEYS = ReceiverFixtures::FORMS.keys.product(ReceiverFixtures::INPUTS.keys, [true, false, nil]).freeze
  REQUESTS = ['8', '268435456 preserved-stack', '536870912', '536870912 sync-yield:other',
              '536870912 sync-yield:audit'].freeze

  def self.environment(injection)
    super.merge('QUENEAU_TEST_CALLS' => '1', 'QUENEAU_TEST_JUMPS' => '1', 'QUENEAU_TEST_HANDLER_JUMPS' => '1',
                'QUENEAU_TEST_SECOND' => injection.end_with?('-2') ? '1' : nil)
  end

  def self.request(pair)
    header = pair.flat_map { |path| [File.size(path), File.extname(path).delete_prefix('.')] }
    bytes = pair.map { |path| File.binread(path) }.join
    REQUESTS.map.with_index do |request, i|
      flags, *args = request.split
      "#{[i, flags, *header, *args].join(' ')}\n".b + bytes
    end.join
  end

  def self.proofs(files)
    paths = files.lines(chomp: true)
    abort 'missing IBF' unless paths.size == ReceiverFixtures::FORMS.size * 2
    ReceiverFixtures::FORMS.each_key.zip(paths.each_slice(2)) do |form, pair|
      pair.zip([false, true]).each do |path, after|
        abort "unexpected IBF #{path}" unless File.basename(path, '.*') == "#{form}-#{after}"
      end
      out, err, status = Open3.capture3(DRIVER, '--ibf', stdin_data: request(pair), binmode: true)
      abort err unless status.success?

      decision = ReceiverFixtures::ACCEPT.include?(form) ? 'block-guards:1' : 'no'
      expected = ['0:no', '1:no', '2:no', '3:no', "4:#{decision}"]
      abort "#{form}: #{out}" unless out.lines(chomp: true).drop(1) == expected
    end
  end

  def self.key(lines)
    tag, key, test, x = lines.first
    abort 'incomplete trace' unless tag == 'A' && lines.last.first == 'R'
    form, side = key.split('-')
    id = [form.to_sym, test.to_sym, { 'true' => true, 'false' => false, 'nil' => nil }.fetch(x)]
    [id, side]
  end

  def self.histories(trace)
    rows = {}
    trace.lines.map(&:split).slice_before { |line| line.first == 'A' }.each do |lines|
      id, side = key(lines)
      pair = rows[id] ||= {}
      abort "duplicate #{id}" if pair.key?(side)

      pair[side] = lines
    end
    abort 'wrong inputs' unless rows.keys.to_set == KEYS.to_set
    rows
  end

  def self.logical_trace(lines, after)
    # Only caller instructions are preceded by L. A child can have
    # exactly the same numeric PCs and must not be relocated.
    trace = []
    locals = nil
    lines.drop(1).each do |line|
      if line.first == 'L'
        abort 'unexpected frame' if locals || line[1] != '-' || line.size != 3
        locals = line
      elsif locals
        abort 'missing method instruction' unless line.first == 'I'
        trace.concat(parent(line, locals, after))
        locals = nil
      else
        trace << line
      end
    end
    HandlerHistory.history([lines.first, *trace.reject { |row| row.first == 'L' }])
    trace
  end

  def self.parent(line, locals, after)
    _, offset, op, *stack = line
    pc = Integer(offset)
    if !after && [6, 7].include?(pc)
      rule = pc == 6 ? %w[dup t] : %w[branchnil t t]
      abort 'unexpected guard' unless [op, *stack] == rule && locals.last == 't'
      return []
    end
    pc -= 3 if !after && pc >= 9
    saved_receiver(pc, op, stack, locals.last)
    [locals, ['I', pc.to_s, op, *stack]]
  end

  def self.saved_receiver(offset, opcode, stack, local)
    if opcode == 'send'
      abort 'missing saved receiver' unless offset == 7 && stack == %w[object t] && local == 't'
    elsif opcode == 'opt_send_without_block'
      abort 'wrong continuation' unless offset == 10 && stack == %w[object t]
    end
  end

  def self.check_runs(rows, injection)
    interrupted = 0
    rows.each do |(form, test, x), pair|
      left = pair.fetch('false')
      right = pair.fetch('true')
      next unless ReceiverFixtures::ACCEPT.include?(form)

      before = logical_trace(left, false)
      after = logical_trace(right, true)
      abort "different traces #{[form, test, x, injection]}" unless before == after
      interrupted += 1 if before.last[1] == 'Interrupt'
    end
    abort "missed #{injection}" unless interrupted.zero? == (injection == 'none')
    interrupted
  end

  def self.saved_slots(lookup)
    { none: 't', one: 'n', two: 'n' }.each do |mode, value|
      lines = lookup.call(:simple, mode)
      resume = lines.index(%w[I 13 opt_send_without_block object t])
      count = lines.count { |line| line.take(2) == %w[E yield] }
      abort 'wrong number of entries' unless count == ReceiverFixtures::INPUTS.fetch(mode)
      abort 'lost the saved receiver' unless resume && lines[resume - 1] == ['L', '-', value] && lines.last == %w[R 42]
    end
  end

  def self.repeats(lookup)
    # The second yield retried or redone is still the second yield.
    [%i[retry failed], %i[redo two]].each do |form, mode|
      lines = lookup.call(form, mode)
      abort 'missing retry or redo' unless lines.include?(%w[E mark 3]) && lines.last == %w[R 42] &&
                                           lines.count { |line| line.take(2) == %w[E yield] } == 2
    end
  end

  def self.controls(rows)
    lookup = ->(form, test) { rows.fetch([form, test, true]).fetch('false') }
    saved_slots(lookup)
    repeats(lookup)
    broken = lookup.call(:break, :two)
    abort 'wrong break' unless broken.include?(%w[E clean 2 NilClass]) && broken.last == %w[R 42] &&
                               broken.none? { |line| line.take(3) == %w[E resumed 2] }
    abort 'lost exception' unless lookup.call(:cleanup, :failed).last == %w[R ArgumentError second call]
    abort 'lost cleanup' unless lookup.call(:cleanup, :cleanup).last == %w[R RuntimeError cleanup]
    reread(rows)
  end

  def self.reread(rows)
    %i[one two].each do |mode|
      pair = rows.fetch([:reread, mode, true])
      abort 'missing reread counterexample' unless pair.fetch('false').last == %w[R 0] &&
                                                   pair.fetch('true').last == %w[R 42]
    end
  end

  def self.verify(ruby, dir)
    interrupted = INJECT.sum do |injection|
      files, trace = capture(ruby, dir, injection)
      proofs(files)
      rows = histories(trace)
      controls(rows) if injection == 'none'
      check_runs(rows, injection)
    end
    size = KEYS.count { |form,| ReceiverFixtures::ACCEPT.include?(form) }
    puts "#{size * INJECT.size} paired receiver traces agree including #{interrupted} interrupts"
  end
end

Dir.mktmpdir { |dir| LiveReceiverGuards.verify(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
