# frozen_string_literal: true

require_relative 'read_fixtures'

# Verify both traces at the branch poll, including the stack before the pop.
module ReadChecks
  PAIRS = ReadFixtures::PAIRS
  EXAMPLES = ReadFixtures::EXAMPLES

  def self.traces(ruby, inject)
    env = { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_BRANCH_INTERRUPT' => inject.to_s,
            'QUENEAU_TEST_POLL_INPUTS' => '1', 'QUENEAU_TEST_UNWIND' => nil,
            'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }
    _, trace, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples')
    abort trace unless status.success?

    id = nil
    trace.lines.each_with_object({}) do |line, rows|
      token, *fields = line.split
      case token
      when 'S'
        id = [fields[0].to_sym, fields[1].to_i, fields[2].to_sym]
        rows[id] = [[], nil]
      when 'Q' then rows.fetch(id).first << fields.join
      when 'R' then rows.fetch(id)[1] = fields
      end
    end
  end

  def self.nil_case(key, side, inject)
    polls = %i[conditional discarded].include?(key) && side.zero? ? ['n'] : ['nn']
    polls << 'nn' if key == :extra && side == 1
    return [polls.take(inject), %w[:interrupt ensure]] if inject.between?(1, polls.length)

    [polls, [key == :discarded ? ':last' : 'nil', 'ensure']]
  end

  def self.chain(side, name, inject)
    case name
    when :error then [[], %w[:error ensure]]
    when :one_error then [[], [':error', 'one,ensure']]
    when :downstream then [[], [':error', 'one,touch,ensure']]
    when :bad_nil
      return [[], [':missing', 'one,ensure']] if side.zero?

      [['nn'], [inject == 1 ? ':interrupt' : 'nil', 'one,ensure']]
    when :one_false then [[], [':missing', 'one,ensure']]
    else [[], [':first', 'one,touch,ensure']]
    end
  end

  def self.expected(key, side, name, inject)
    return nil_case(key, side, inject) if name == :nil
    return chain(side, name, inject) if key == :chain
    return [[], [':last', 'touch,ensure']] if %i[extra discarded].include?(key)
    return [[], EXAMPLES.fetch(name)] unless side.zero?

    case name
    when :counter then [[], [':first', 'read,read,touch,ensure']]
    when :later then [[], %w[:error ensure]]
    when :change then [[], [':second', 'touch,ensure']]
    when :falsy then [['ff'], [inject == 1 ? ':interrupt' : 'false', 'ensure']]
    else [[], EXAMPLES.fetch(name)]
    end
  end

  def self.check(ruby, inject)
    rows = traces(ruby, inject)
    count = PAIRS.each_key.sum { |k| ReadFixtures.samples(k).size * 2 }
    abort "missing samples (#{rows.size})" unless rows.size == count

    rows.each do |id, actual|
      want = expected(*id, inject)
      abort "reads #{[id, inject, want, actual].inspect}" unless want == actual
    end
    rows.size
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  ReadFixtures.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  count = (0..2).sum { |inject| ReadChecks.check(ARGV.fetch(0), inject) }
  puts "#{count} short-circuit executions checked, including interrupts and violated assumptions"
end
