# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/named_sources'
require_relative '../tool/cop_audit/unsafe_gems'

class CopAuditNamesTest < RepoTest
  def test_unused_gems_are_not_opened
    Dir.mktmpdir do |dir|
      roots = CopAudit::UnsafeGems::GEMS.map { |name| File.join(dir, name, 'lib') }
      roots.each_with_index do |root, index|
        next if index % 3 == 1

        FileUtils.mkdir_p(root)
      end
      list = File.join(dir, 'roots')
      File.write(list, roots.join("\n"))
      assert_kind_of CopAudit::UnsafeGems, CopAudit::UnsafeGems.new('discovery', list)
      assert_raises(Errno::ENOENT) { CopAudit::UnsafeGems.new('validation', list) }
      File.write(list, roots.reverse.join("\n"))
      assert_raises(RuntimeError) { CopAudit::UnsafeGems.new('discovery', list) }
    end
  end

  def test_named_input_may_precede_the_changed_interval
    site = { before: [4, 8], after: [4, 7], numeric_source: { pc: 2, reversed: false }, requires: ['number:i'] }
    select = CopAudit::NamedReads.new(site)
    inputs = [0, 2, 7].map { |pc| { pc: pc, name: 'i' } }
    left = { reads: inputs.take(2) }
    right = { reads: inputs }
    assert_equal([[inputs[1]], [inputs[1]]], select.both([left, right]).map { |op| op[:uses]['number:i'] })
    assert_raises(RuntimeError) { select.both([right, left]) }
    assert_raises(RuntimeError) { select.both([left, { reads: [inputs.first] }]) }
    assert_raises(RuntimeError) { select.both([left]) }
  end

  def test_a_replay_of_a_repeated_read_keeps_its_two_source_pcs
    term = 'non-false:local:s'
    site = { before: [6, 14], after: [6, 11], rule: CopAudit::NamedReads::REPEATED, requires: [term] }
    select = CopAudit::NamedReads.new(site)
    reads = [6, 12].map { |pc| { pc: pc, name: 's' } }
    result = select.both([{ reads: reads }, { reads: reads.take(1) }])
    assert_equal([reads, reads.take(1)], result.map { |op| op[:uses][term] })
    assert_raises(RuntimeError) { select.both([{ reads: reads.take(1) }] * 2) }
  end
end
