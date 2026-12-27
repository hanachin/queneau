# frozen_string_literal: true

# Shared driver for the fixed read and cache fixtures. Capture every
# branch poll in evaluation order before reading the final outcome.
module BranchSamples
  def self.check_modes(ruby, fixture, jumps: false, injections: [0, 1], nested: false)
    injections.product([false, true]).sum do |inject, specialized|
      rows = collect(ruby, fixture, inject, specialized: specialized, jumps: jumps, nested: nested)
      yield rows, inject
      rows.size
    end
  end

  def self.environment(inject, specialized: false, jumps: false, nested: false)
    { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_BRANCH_INTERRUPT' => inject.to_s,
      'QUENEAU_TEST_JUMPS' => jumps ? '1' : nil,
      'QUENEAU_TEST_SPECIALIZED' => specialized ? '1' : nil,
      'QUENEAU_TEST_POLL_INPUTS' => '1', 'QUENEAU_TEST_UNWIND' => nested ? 'observe' : nil,
      'QUENEAU_TEST_NESTED' => nested ? '1' : nil, 'QUENEAU_TEST_REPEAT' => nil,
      'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }
  end

  def self.collect(ruby, fixture, inject, **)
    _, trace, status = Open3.capture3(environment(inject, **), ruby, '--disable-gems', fixture, '--samples')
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
