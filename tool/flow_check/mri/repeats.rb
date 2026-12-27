# frozen_string_literal: true

require_relative 'repeat_fixtures'
require_relative 'nested'

# The injection counter spans all entries in a method invocation.
class LiveRepeats < LiveNested
  FIXTURES = 'repeat_fixtures.rb'
  DRIVER = File.expand_path('../.lake/build/bin/repeat-check', __dir__)
  LAWS = (LiveBranches::LAWS + %w[sync-yield:visit]).freeze
  INJECT = (LiveNested::INJECT + %w[rescue-skip rescue-skip-2 block-leave-2
                                    redo-pass redo-pass-2 redo-jump redo-jump-2]).freeze
  PER_RUN = RepeatFixtures::MODES.size * 4 * RepeatFixtures::TESTS.size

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
