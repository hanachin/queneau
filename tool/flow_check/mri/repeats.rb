# frozen_string_literal: true

require_relative 'repeat_fixtures'
require_relative 'nested'

# The injection counter spans all entries in a method invocation.
class LiveRepeats < LiveNested
  FIXTURES = 'repeat_fixtures.rb'
  DRIVER = File.expand_path('../.lake/build/bin/repeat-check', __dir__)
  LAWS = (LiveBranches::LAWS + %w[sync-yield:visit yield-truthy:visit:x]).freeze
  INJECT = (LiveNested::INJECT + %w[rescue-skip rescue-skip-2 block-leave-2
                                    redo-pass redo-pass-2 redo-jump redo-jump-2]).freeze
  PER_RUN = RepeatFixtures::MODES.size * 4 * RepeatFixtures::TESTS.size

  # Stored nil is inside the contract. Direct nil and false on the
  # second yield deliberately test the boundary of the stronger one.
  def self.predictions(pair, driver, laws)
    saved = File.basename(pair.first).split('-')[1] == 'true'
    selected = saved ? laws.map { |law| law.sub('yield-truthy:', 'yield-non-false:') } : laws
    super(pair, driver, selected)
  end

  def self.category(saved, test, events)
    return 'within premises' unless events.any? { |event| event.match?(/\Aentry \d+ [fn]\b/) }

    super
  end

  def self.environment(injection)
    second = injection.end_with?('-2') && injection != 'gate-2'
    super.merge('QUENEAU_TEST_REPEAT' => '1', 'QUENEAU_TEST_SECOND' => second ? '1' : nil)
  end
end

Dir.mktmpdir { |dir| LiveRepeats.verify(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
