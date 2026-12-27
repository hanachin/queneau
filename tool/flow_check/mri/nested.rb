# frozen_string_literal: true

require_relative 'nested_fixtures'
require_relative 'handlers'

# Validate each physical resume PC before comparing logical events.
class LiveNested < LiveHandlers
  FIXTURES = 'nested_fixtures.rb'
  DRIVER = File.expand_path('../.lake/build/bin/nested-check', __dir__)
  LAWS = (LiveBranches::LAWS + %w[single-yield:visit]).freeze
  INJECT = (LiveHandlers::INJECT + %w[block-leave block-pop ensure-pop-2 rescue-pop-2]).freeze
  PER_RUN = NestedFixtures::MODES.size * 4 * NestedFixtures::TESTS.size

  def self.handler_pc(event, stop, result)
    name, index = event.split('@')
    return event unless index

    count = Integer(index) + (name == 'rescue' ? 0 : 1)
    widths = result.fetch('cleanup_actions').take(count).sum { |action| action == 'value' ? 6 : 8 }
    pc = stop + widths + (name == 'rescue' ? 1 : 0)
    "#{name} #{pc}"
  end

  def self.environment(injection)
    second = injection.end_with?('pop-2')
    super.merge('QUENEAU_TEST_UNWIND' => injection.delete_suffix('-2'), 'QUENEAU_TEST_NESTED' => '1',
                'QUENEAU_TEST_SECOND' => second ? '1' : nil)
  end
end

Dir.mktmpdir { |dir| LiveNested.verify(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
