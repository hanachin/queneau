# frozen_string_literal: true

# Shared driver for the fixed read and cache fixtures. Capture every
# branch poll in evaluation order before reading the final outcome.
module BranchSamples
  def self.check_modes(ruby, fixture, **)
    check_each_mode(ruby, fixture, **) { |rows, inject, _| yield rows, inject }
  end

  def self.check_each_mode(ruby, fixture, injections: [0, 1], **)
    injections.product([false, true]).sum do |inject, specialized|
      rows = collect(ruby, fixture, inject, specialized: specialized, **)
      yield rows, inject, specialized
      rows.size
    end
  end

  def self.environment(inject, specialized: false, jumps: false, nested: false, handler_jumps: false)
    { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_BRANCH_INTERRUPT' => inject.to_s,
      'QUENEAU_TEST_HANDLER_JUMPS' => handler_jumps ? '1' : nil,
      'QUENEAU_TEST_JUMPS' => jumps ? '1' : nil,
      'QUENEAU_TEST_SPECIALIZED' => specialized ? '1' : nil,
      'QUENEAU_TEST_POLL_INPUTS' => '1', 'QUENEAU_TEST_UNWIND' => nested ? 'observe' : nil,
      'QUENEAU_TEST_NESTED' => nested ? '1' : nil, 'QUENEAU_TEST_REPEAT' => nil,
      'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }
  end

  def self.collect(ruby, fixture, inject, write: nil, **)
    env = environment(inject, **).merge('QUENEAU_TEST_BRANCH_WRITE' => write)
    _, trace, status = Open3.capture3(env, ruby, '--disable-gems', fixture, '--samples')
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
end
