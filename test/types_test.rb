# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../lib/queneau/types/project'
require_relative '../lib/queneau/types/site'

class TypesTest < RepoTest
  CODE = <<~RUBY
    class Session
      def current_user = User.new
      def label
        "猫"; current_user; current_user&.name
      end
    end
  RUBY

  def test_options_do_not_change_comparison_sources_or_grant_trust_to_an_adapter
    options = Queneau::ComparisonOptions.new
    parser = OptionParser.new
    options.register(parser)
    parser.parse(%w[--lean --types=typeprof,rbs,rbs --trust=rbs:Session#current_user:non-nil])
    assert_equal %w[iseq flow], options.policy[:sources]
    assert_equal %w[rbs typeprof], options.types.origins
    assert_equal [{ origin: 'rbs', owner: 'Session', method: 'current_user', property: 'non-nil' }],
                 options.types.grants
    parser.parse(%w[--trust=typeprof:Session#current_user:truthy])
    assert_equal 2, options.types.grants.size
    parser.parse(%w[--trust=typeprof:Session#current_user/1:truthy])
    assert_equal(%w[current_user current_user current_user/1], options.types.grants.map { |g| g[:method] })
    assert_equal %w[iseq flow], options.policy[:sources]
  end

  def test_an_explicit_scope_is_required
    assert_includes cli('--types=rbs', exit_code: 2), '--lean'
    assert_includes cli('--lean', '--types=x', exit_code: 2), '--types'
    assert_includes cli('--lean', '--types=rbs', '--compare=node-ids', exit_code: 2), 'node-ids'
    %w[Session#current_user rbs rbs:current_user rbs:*#current_user:truthy rbs:Session#current_user:unknown
       other:Session#current_user:truthy rbs:Session#lookup/0:truthy rbs:Session#lookup/01:truthy
       rbs:Session#lookup/*:truthy rbs:Session#lookup/0/kw:truthy rbs:Session#lookup/1/kw/id/id:truthy
       rbs:Session#lookup/0/block:truthy rbs:Session#lookup/block:truthy rbs:Session#lookup/1/block/block:truthy
       rbs:Session#lookup/1/block/kw/id/id:truthy rbs:Session#lookup/01/block/kw/id:non-nil
       rbs:Session#lookup/01/kw/id:truthy rbs:Session#lookup/0/kw/**:non-nil].each do |grant|
      assert_includes cli('--lean', "--trust=#{grant}", exit_code: 2), '--trust'
    end
  end

  def test_untracked_files_unsaved_edits_and_signatures_are_in_the_snapshot
    project({ 'a.rb' => CODE, 'sig/a.rbs' => 'class Session; end' }) do
      first = Queneau::Types::Project.directory
      File.write('guest.rb', 'Session.new(nil).label')
      second = Queneau::Types::Project.directory
      refute_equal first.id, second.id
      changed = second.overlay('a.rb' => CODE.delete('&'))
      refute_equal second.id, changed.id
      assert_equal changed.id, changed.overlay('a.rb' => CODE.delete('&')).id
      File.write('sig/a.rbs', '# empty')
      refute_equal second.id, Queneau::Types::Project.directory.id
      assert_equal first.id, Queneau::Types::Project.git(Queneau::Repository.open, 'HEAD').id
      assert_equal first.id, first.overlay({}).id
      assert_equal second.id, changed.overlay('a.rb' => CODE).id
      assert_raises(Queneau::Types::Unavailable) { first.overlay('../a.rb' => CODE) }
      File.symlink('a.rb', 'alias.rb')
      assert_raises(Queneau::Types::Unavailable) { Queneau::Types::Project.directory }
    end
  end

  def test_a_node_on_the_same_line_in_the_same_method_is_not_the_same_call
    parsed = Queneau::Verifier.parse(CODE, 'a.rb').value
    label = parsed.statements.body.first.body.body.last
    call = label.body.body.last.receiver
    info = destination(CODE, root: label.node_id, node: call.node_id)
    assert_equal 'Session', info.owner
    assert_equal 'label', info.caller
    assert_equal [4, 25, 4, 37], info.span
    assert_equal [2, 2, 2, 29], info.definition
    assert_raises(Queneau::Types::Unavailable) { destination(CODE, root: label.node_id, node: call.node_id + 1) }
    assert_raises(Queneau::Types::Unavailable) { destination(CODE, root: label.node_id + 1, node: call.node_id) }
  end

  private

  def destination(text, root:, node:)
    project = Queneau::Types::Project.new('a.rb' => text)
    site = { 'rootBefore' => root, 'nodeBefore' => node, 'method' => 'current_user', 'flags' => 28, 'argc' => 0 }
    Queneau::Types::Site.locate(project, 'a.rb', site, 'Before')
  end
end
