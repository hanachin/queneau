# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/mri/omission'
require_relative '../tool/flow_check/mri/conversion_omission'

class LeanOmissionTest < RepoTest
  BIN = File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__).freeze
  LEAN = "--lean=#{BIN}".freeze
  FIRST = 'non-false:current_user'
  SECOND = 'unobserved-repeat:current_user'
  GRANT = '--trust=rbs:Session#current_user:truthy'
  COP = 'Style/SafeNavigation'
  SESSION = <<~RUBY.freeze
    class User
      def name = 41
    end

    class Session
      def current_user = (@user ||= User.new)
      #{Omission::PAIR.first}
    end

    Session.new.label
  RUBY
  SIG = "class Session\n  def current_user: () -> User\nend\n"
  TARGET = SESSION.sub(*Omission::PAIR).freeze

  def result(pair, *laws)
    Queneau::VerificationPool.open(1, lean: BIN, assume: laws) do |pool|
      pool.map([pair]) do |(left, right), worker|
        worker.verifier(left, 'session.rb', sources: %w[iseq flow guards],
                                            compare_local_variable_names: true, compare_line_numbers: true)
              .compare(right)
      end.first
    end
  end

  def test_a_return_condition_and_a_repeat_contract_are_independent
    plain = Omission::PAIR
    handled = plain.map do |code|
      "#{code.sub(' = ', '; ')}; rescue Interrupt; :missing; ensure; done; end"
    end
    [plain, handled].each do |pair|
      [[], [FIRST], [SECOND], ['truthy:current_user'], ['pure:current_user'], [SECOND, 'non-nil:current_user'],
       [FIRST, 'unobserved-repeat:other'], [FIRST, 'unobserved-branch-polls']].each do |laws|
        assert_equal 'ISeq', result(pair, *laws).reason, laws.inspect
      end
      [SECOND, 'pure:current_user'].each do |read|
        assert_equal 'prism_repeated_read', result(pair, FIRST, read).matched_by
      end
      assert_equal 'prism_repeated_read', result(pair, 'truthy:current_user', SECOND).matched_by
      assert_equal 'ISeq', result([pair.first, pair.last.sub('.name', '.number')], FIRST, SECOND).reason
      changed = pair.first.sub('&& current_user.', '&& other.')
      assert_equal 'ISeq', result([changed, pair.last], FIRST, SECOND).reason
    end
  end

  def test_real_safe_navigation_never_uses_a_type_in_place_of_a_repeated_call
    trees = %w[cop all].map do |mode|
      project({ 'session.rb' => SESSION, 'sig/session.rbs' => SIG }) do
        flags = [LEAN, '--only', COP, '-j1']
        assert_empty cli(*flags, '--diff', GRANT)
        preview = cli(*flags, '--preview', GRANT, '--explain')
        failure = preview.find { |row| row[:event] == 'decision' }
        assert_equal 'held', failure[:status]
        needed = failure.dig(:explanation, 0, :proof, :hypothesis, :sites, 0)
        assert_equal 'current_user', needed[:subject]
        assert_equal [FIRST, SECOND], needed[:requires].sort
        assert_equal 0, preview.last[:type_processes]
        assert_empty cli(*flags, '--diff', GRANT, "--assume=#{FIRST}")
        laws = "--assume=#{FIRST},#{SECOND}"
        rows = cli(*flags, "--commit=#{mode}", laws, '--explain')
        row = rows.find { |r| r[:event] == 'decision' }
        assert row[:unsafe]
        assert_equal 'prism_repeated_read', row[:matched_by]
        assert_equal [FIRST, SECOND], row.dig(:explanation, 0, :proof, :assume)
        assert_equal TARGET, File.read('session.rb')
        verify = [LEAN, "--verify=#{mode}", 'HEAD^..HEAD']
        assert_equal 'verified', cli(*verify, laws).first[:event]
        history = cli(*verify, laws, '--explain').first
        assert_equal row[:explanation], history.dig(:explanation, :'session.rb')
        [GRANT, "--assume=#{FIRST}", "--assume=#{SECOND}"].each do |arg|
          assert_includes cli(*verify, arg, exit_code: 2), 'verification failed'
        end
        git('rev-parse', 'HEAD^{tree}')
      end
    end
    assert_equal trees.first, trees.last
  end

  def test_retained_conversion_and_erased_conversion
    keep = ['def f(x) = x.to_s&.strip', 'def f(x) = x.to_s.strip']
    drop = ["'abc'.to_s", "'abc'"]
    assert_equal 'ISeq', result(keep).reason
    assert_nil result(keep, 'non-nil:to_s').reason
    assert_nil result(keep, 'string-conversion').reason
    assert_equal 'ISeq', result(drop).reason
    assert_equal 'ISeq', result(drop, 'truthy:to_s').reason
    assert_nil result(drop, 'string-conversion').reason
    assert_equal 'ISeq', result(['x.to_s', 'x'], 'string-conversion').reason
    assert_equal 'ISeq', result(["'abc'.to_s", "'xyz'"], 'string-conversion').reason
  end

  def test_only_the_identity_contract_can_erase_a_literal_send
    left, right = ConversionOmission::PAIR
    assert_equal 'ISeq', result([left, right], 'truthy:to_s').reason
    assert_equal 'prism_conversion_guards', result([left, right], 'string-conversion').matched_by
    project({ 'label.rb' => left }, config: CONFIG.sub('disable', 'enable')) do
      flags = [LEAN, '--only', 'Lint/RedundantTypeConversion']
      assert_empty cli(*flags, '--diff', '--assume=truthy:to_s')
      row = cli(*flags, '--assume=string-conversion').find { |r| r[:event] == 'decision' }
      refute row[:unsafe]
      assert_equal 'prism_conversion_guards', row[:matched_by]
      assert_equal right, File.read('label.rb')
    end
  end
end
