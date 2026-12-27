# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/experiments/site_inventory'
require_relative '../tool/flow_check/mri/frame_fixtures'

# Exercise the production branch, including IBF compilation from actual
# RuboCop proposals. The MRI source is read and compiled, never executed.
class LeanBodyTest < RepoTest
  COP = 'Style/NumericPredicate'
  NUMBER = 'numeric-predicates'
  LAWS = [NUMBER, 'number:n', 'number:@addr', 'number:addr', 'number:prefixlen'].freeze

  def test_numeric_branches_and_actual_rescue_and_ensure_children
    path = ENV.fetch('IPADDR_SOURCE') { File.join(RbConfig::CONFIG.fetch('rubylibdir'), 'ipaddr.rb') }
    files = { 'ipaddr.rb' => File.read(path), 'frames.rb' => FrameFixtures::BEFORE }
    project(files) do
      inspector = Queneau::Inspector.new([COP])
      files.each do |name, text|
        batch = inspector.propose(name, text, COP)
        assert_equal(name == 'ipaddr.rb' ? 6 : 7, batch.pending)
        File.write(name, batch.text)
      end
      assert_equal FrameFixtures::AFTER, File.read('frames.rb')
      git('commit', '-qam', 'numeric predicates')
      report = SiteInventory.new(Dir.pwd, LAWS.join(',')).run.fetch(:files)
      report.each_value do |row|
        assert_equal 'prism_numeric_predicates', row.fetch(:matched_by)
        assert_equal 'Site.Exec.Stack.binary', row.fetch(:conditional)
        assert_equal 'Site.Exec.Stack.Local.binary', row.fetch(:sources)
        assert_includes row.fetch(:observes), 'poll-inputs'
        assert_includes row.fetch(:observes), 'divergence'
      end
      check_ipaddr(report.fetch('ipaddr.rb').fetch(:bodies))
      check_handlers(report.fetch('frames.rb').fetch(:bodies))
      verify = %w[--verify=all HEAD^..HEAD -j1]
      binary = "--lean=#{SiteInventory::CHECKER}"
      assert_equal 'verified', cli(binary, "--assume=#{LAWS.join(',')}", *verify).first.fetch(:event)
      LAWS.each do |law|
        args = law == NUMBER ? [] : ["--assume=#{(LAWS - [law]).join(',')}"]
        assert_includes cli(binary, *args, *verify, exit_code: 2), 'verification failed'
      end
    end
  end

  def test_calls_across_changed_methods_and_rescue
    project({ 'calls.rb' => FrameFixtures::CALLS }) do
      batch = Queneau::Inspector.new([COP]).propose('calls.rb', FrameFixtures::CALLS, COP)
      assert_equal 10, batch.pending
      assert_equal FrameFixtures::EDITED_CALLS, batch.text
      File.write('calls.rb', batch.text)
      git('commit', '-qam', 'recursive predicates')
      laws = [NUMBER, 'number:n', 'number:depth']
      report = SiteInventory.new(Dir.pwd, laws.join(',')).run.fetch(:files).fetch('calls.rb')
      assert_equal 'Site.Exec.Stack.binary', report.fetch(:conditional)
      bodies = report.fetch(:bodies)
      assert_equal 5, bodies.size
      expected = { 'check' => 5, 'drive' => 2, 'rescue in check' => 2, 'ensure in check' => 1, 'rescue in drive' => 1 }
      assert_equal(expected, bodies.to_h { |row| [row.fetch(:label), row.fetch(:on_each_visit).size] })
      verify = ["--lean=#{SiteInventory::CHECKER}", '--verify=all', 'HEAD^..HEAD', '-j1']
      assert_equal 'verified', cli("--assume=#{laws.join(',')}", *verify).first.fetch(:event)
      assert_includes cli("--assume=#{laws.take(2).join(',')}", *verify, exit_code: 2), 'verification failed'
    end
  end

  def test_branch_destination_handler_and_effect_changes_are_held
    edited = FrameFixtures::AFTER
    controls = [edited.sub('if n.positive?', 'unless n.positive?'),
                edited.sub('mark(choice)', 'mark(choice); extra'),
                edited.sub('retry if', 'return if'),
                edited.sub('rescue', 'rescue TypeError'),
                edited.sub('recover(n.zero?)', 'recover(n.negative?)'),
                edited.sub('finish(n.positive?)', 'finish(!n.positive?)'),
                edited.sub('choice = n.negative?', 'choice = n.positive?')]
    options = Queneau::ComparisonOptions.new
    OptionParser.new { |parser| options.register(parser) }.parse(%w[--lean])
    Queneau::VerificationPool.open(1, lean: SiteInventory::CHECKER, assume: LAWS) do |pool|
      results = pool.map([edited, *controls]) do |candidate, worker|
        worker.verifier(FrameFixtures::BEFORE, 'frames.rb', **options.policy).compare(candidate)
      end
      assert_equal 'prism_numeric_predicates', results.first.matched_by
      controls.zip(results.drop(1)).each do |candidate, result|
        refute_equal edited, candidate
        assert result.reason, candidate
      end
    end
  end

  private

  def check_ipaddr(bodies)
    assert_equal(%w[unspecified? set mask!], bodies.map { |body| body.fetch(:label) })
    bodies.zip(%w[@addr addr prefixlen]).each do |row, name|
      assert row.fetch(:branch)
      assert row.fetch(:size_changed)
      first, second = row.fetch(:on_each_visit)
      [first, second].each do |visit|
        source = visit.fetch(:numeric_source)
        assert_equal(name == '@addr' ? 'instance' : 'local', source.fetch(:kind))
        assert_operator source.fetch(:pc), :<, visit.fetch(:before).first
        name == 'addr' ? assert_equal(0, source.fetch(:argument)) : assert_nil(source.fetch(:argument))
      end
      assert_equal [NUMBER, "number:#{name}"], first.fetch(:requires)
      assert_equal first.fetch(:requires), second.fetch(:requires)
      assert_equal first.fetch(:before).first, first.fetch(:after).first
      assert_equal second.fetch(:before).first - 1, second.fetch(:after).first
      assert_equal [NUMBER, NUMBER], row.fetch(:rules)
    end
  end

  def check_handlers(bodies)
    assert_equal(['check', 'rescue in check', 'ensure in check'], bodies.map { |body| body.fetch(:label) })
    assert_equal([5, 2, 1], bodies.map { |body| body.fetch(:on_each_visit).size })
    parent = bodies.first
    assert_equal [[0, 0], [8, 7]], parent.fetch(:entries)
    assert parent.fetch(:handlers)
    site = parent.fetch(:on_each_visit).fetch(1)
    assert_equal [3, 5], site.fetch(:active)
    assert_equal [[38, 34], [49, 44]], site.fetch(:resume)
  end
end
