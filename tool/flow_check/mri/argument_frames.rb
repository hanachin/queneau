# frozen_string_literal: true

require 'digest'
require 'json'
require 'open3'
require 'tmpdir'
require_relative 'argument_fixtures'

# Feed exactly the two executed images to Lean. The return premise is
# *not* supplied by this probe. Check where it could be used, including
# the cases whose execution shows it would be false.
class ArgumentFrames
  DRIVER = File.expand_path('../.lake/build/bin/flow-check', __dir__)
  ENVIRONMENT = { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_CALLS' => '1',
                  'QUENEAU_TEST_NESTED' => '1', 'QUENEAU_TEST_UNWIND' => 'observe' }.freeze
  INPUTS = { 'n' => 'n', 't' => 't', 'f' => 'f', 'number' => '17' }.freeze

  def self.run(ruby, dir)
    frames, pairs = execute(ruby, dir)
    ArgumentFixtures::FORMS.each_key.zip(pairs) do |kind, pair|
      site = question(kind, pair)
      new(kind, site).check(frames)
    end
    abort 'extra MRI records' unless frames.empty?

    puts "#{pairs.size * INPUTS.size} paired traces, caller operands and callee locals, including nil controls"
  end

  def self.execute(ruby, dir)
    path = File.join(__dir__, 'argument_fixtures.rb')
    files, trace, status = Open3.capture3(ENVIRONMENT, ruby, '--disable-gems', path, dir)
    abort trace unless status.success?

    frames = histories(trace)
    pairs = files.lines(chomp: true).each_slice(2).to_a
    abort 'wrong number of images' unless pairs.length == ArgumentFixtures::FORMS.length

    [frames, pairs]
  end

  def self.histories(trace)
    observations = {}
    trace.lines.map(&:split).slice_before { |line| line.first == 'A' }.each do |lines|
      tag, kind, after, id = lines.shift
      key = [kind.to_sym, after, id]
      abort "unexpected record #{key.inspect}" if tag != 'A' || observations.key?(key) || lines.last.first != 'R'

      observations[key] = lines
    end
    observations
  end

  def self.request(kind, pair)
    header = pair.zip([false, true]).flat_map do |path, after|
      abort "unexpected image #{path}" unless File.basename(path, '.*') == "#{kind}-#{after}"

      [File.size(path), File.extname(path).delete_prefix('.')]
    end
    data = pair.map { |path| File.binread(path) }.join
    request = [1, 'ask', *header, Digest::SHA256.hexdigest(data)].join(' ')
    "#{request}\n".b + data
  end

  def self.question(kind, pair)
    out, err, status = Open3.capture3(DRIVER, '--ibf', stdin_data: request(kind, pair), binmode: true)
    abort err unless status.success?

    query = JSON.parse(out.lines.last.delete_prefix('1:'))
    conditions = query.fetch('conditions')
    abort "#{kind} #{query}" unless conditions.one? && conditions.first.fetch('required') == 'non-nil'

    conditions.first.fetch('site')
  end

  def initialize(kind, site)
    @kind = kind
    @site = site
    @n = site.fetch('argc')
    @pc = site.fetch('pc').to_s
    @accepted = ArgumentFixtures::ACCEPT.include?(kind)
    abort "#{kind} #{site}" unless @accepted == site.key?('forwarded')
    keys = ArgumentFixtures::FORMS.fetch(kind)[3].scan(/(\w+):/).flatten
    abort "wrong keys #{@kind}" unless keys == site.fetch('keywords', [])
  end

  def check(frames)
    INPUTS.each do |id, input|
      locals = @n == 1 ? [input] : ['73', input]
      values = [false, true].map do |side|
        rows = frames.delete([@kind, side.to_s, id])
        check_slots(rows, locals)
        rows.last.fetch(1)
      end
      expected = if @kind == :reassigned || (input == 'n' && !%i[swapped swap_values reversed].include?(@kind))
                   %w[0 42]
                 else
                   %w[42 42]
                 end
      abort "#{@kind} #{id} #{values}" unless values == expected
    end
  end

  def check_slots(rows, locals)
    caller = @kind == :caller ? ['0', *locals] : locals
    abort 'unexpected entry' unless rows.first == ['L', '-', *caller]
    at = rows.index { |r| r.take(3) == ['I', @pc, 'opt_send_without_block'] }
    abort "missing retained call #{@kind}" unless at

    stack = rows.fetch(at).drop(3)
    actual = operands(locals)
    abort "wrong argument order #{stack}" unless stack == [*actual, 'object']
    check_callee(rows.fetch(at + 1), actual)
    return unless @accepted

    slots = @site.fetch('forwarded').fetch('slots')
    abort 'wrong caller slots' unless slots.reverse.map { |slot| caller.fetch(slot) } == actual
  end

  def check_callee(entry, stack)
    values = @kind == :reversed ? stack.reverse : stack
    if @site.key?('keywords')
      # With all keywords required, MRI's extra bits slot holds zero.
      values = ['0', *values]
    end
    abort "wrong callee inputs #{@kind}" unless entry == ['L', (@pc.to_i + 2).to_s, *values]
  end

  def operands(locals)
    case @kind
    when :reassigned then ['n']
    when :swapped, :swap_values then locals.reverse
    else locals
    end
  end
end

Dir.mktmpdir('queneau-argument-frames-') { |dir| ArgumentFrames.run(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
