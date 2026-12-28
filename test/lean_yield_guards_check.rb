# frozen_string_literal: true

require_relative 'test_helper'

class LeanYieldGuardsTest < RepoTest
  COP = 'Style/SafeNavigation'
  CALL = 'sync-yield:map'
  WEAK = 'yield-non-false:map:x'
  STRONG = 'yield-truthy:map:x'
  MATCH = 'prism_yield_guards'

  # All changes come from RuboCop. Keep the three sets disjoint so that
  # losing a proof cannot be hidden by an unexpected acceptance elsewhere.
  CASES = {
    guards: ['xs.map { |x| x && x.foo if x }',
             'xs.map { |x| if x; x && x.foo; end }'],
    non_false: ['xs.map { |x| x && x.foo }',
                'xs.map { |x| a = x && x.foo; a }',
                'xs.map { |x| x && x.foo(1) }',
                'xs.flat_map { |x| xs.map { |y| y && y.bar } }',
                'xs.filter_map { |x| x && x.foo }'],
    truthy: ['xs.map { |x| x.foo if x }',
             'xs.map { |x| if x && x.foo; yes; else; no; end }',
             'xs.map { |x| if x && x.foo; yes; end }',
             'xs.map { |x| x && x.foo && x.foo.bar }'],
    held: ['xs.map { |x| next unless x; x && x.foo }',
           'xs.map { |x,y| [x && x.foo, y && y.bar] }',
           'xs.map { |x| next unless x; x && x.foo if ok }',
           'xs.map { |(x,y)| x && x.foo }',
           'xs.map { |x, y=1| x && x.foo }',
           'xs.map { |x| [x && x.foo, x && x.bar] }',
           'xs.map { |x| next if x.nil?; x && x.foo }',
           'xs.map { |x| next if !x; x && x.foo }',
           'xs.map { |x| x && x.foo rescue nil }']
  }.transform_values(&:freeze).freeze

  def compare(pairs, assumptions)
    Queneau::VerificationPool.open(1, lean: true, assume: assumptions) do |pool|
      pool.map(pairs) do |(before, after), worker|
        verifier = worker.verifier(before, 'example.rb', sources: %w[iseq flow guards], parsers: %w[prism],
                                                         compare_line_numbers: true, compare_local_variable_names: true,
                                                         compare_vcall: true)
        verifier.compare(after).matched_by
      end
    end
  end

  def test_rubocop_proposals_by_weakest_sufficient_input
    inspector = Queneau::Inspector.new([COP])
    pairs = CASES.values.flatten.map do |body|
      before = "def f(xs)\n  #{body}\nend\n"
      after = inspector.propose('example.rb', before, COP).text
      refute_equal before, after
      [before, after]
    end
    inputs = %w[non-false truthy].map do |kind|
      %w[map filter_map].flat_map { |m| ["sync-yield:#{m}", "yield-#{kind}:#{m}:x", "yield-#{kind}:#{m}:y"] }
    end
    [[], [CALL], *inputs].zip([[], [], [:non_false], %i[non_false truthy]]).each do |args, accepted|
      expected = CASES.flat_map do |name, examples|
        outcome = accepted.include?(name) ? MATCH : nil
        outcome = 'prism_guards' if name == :guards
        [outcome] * examples.size
      end
      assert_equal expected, compare(pairs, args)
    end
  end

  def test_scope_and_invalidation
    bodies = ['xs.map { |x, y| x && x.foo }', 'xs.map { |y, x| x && x.foo }',
              'xs.map { |x, y| y && y.foo }', 'xs.map { |y| x = y; x && x.foo }',
              'xs.map { |x| x = false; x && x.foo }', 'xs.map { |x| mutate; x && x.foo }',
              'xs.map { |x| xs.each { |x| x && x.foo } }', 'xs.each { |x| x && x.foo }']
    pairs = bodies.map { |src| [src, src.sub('x && x.', 'x&.').sub('y && y.', 'y&.')] }
    assert_equal [MATCH, MATCH] + ([nil] * 6), compare(pairs, [CALL, STRONG])
    assert_equal [nil] * 8, compare(pairs, [CALL, 'truthy:x'])
    before, after = pairs.first
    assert_equal [nil, nil], compare([[before, after.sub('foo', 'bar')], [before, after.sub('map', 'each')]],
                                     [CALL, STRONG, 'sync-yield:each', 'yield-truthy:each:x'])
  end

  def test_a_truthy_argument_can_skip_the_first_test_but_not_the_second_send
    before = 'xs.map { |x| x && x.foo && x.foo.bar }'
    after = 'xs.map { |x| x&.foo && x.foo.bar }'
    assert_equal after, Queneau::Inspector.new([COP]).propose('example.rb', before, COP).text
    pair = [before, after]
    assert_equal [nil], compare([pair], [CALL, WEAK])
    assert_equal [MATCH], compare([pair], [CALL, STRONG])
    assert_equal [nil], compare([[before, 'xs.map { |x| x&.foo&.bar }']], [CALL, STRONG])
  end

  def test_verify_all_requires_the_contract_for_every_changed_block
    before = "xs.map { |x| x && x.foo }\nxs.filter_map { |y| y && y.bar }\n"
    map = "--assume=#{CALL},#{WEAK}"
    other = '--assume=sync-yield:filter_map,yield-non-false:filter_map:y'
    project({ 'a.rb' => before, 'b.rb' => before }) do
      assert_equal 1, cli(map, other, '--only', COP, '-j2', '--commit=all').last[:commits]
      %w[a.rb b.rb].each do |path|
        assert_equal "xs.map { |x| x&.foo }\nxs.filter_map { |y| y&.bar }\n", File.read(path)
      end
      verify = %w[--verify=all HEAD~1..HEAD]
      assert_includes cli(map, *verify, exit_code: 2), 'verification failed'
      assert_includes cli(other, *verify, exit_code: 2), 'verification failed'
      assert_equal({ 'a.rb': MATCH, 'b.rb': MATCH }, cli(map, other, *verify).first[:matched_by])
    end
  end
end
