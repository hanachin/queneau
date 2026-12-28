# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/conditions'
require_relative '../tool/cop_audit/snapshot'

class LeanConditionsTest < Minitest::Test
  QUERY = 'def label; current_user&.name; end'
  BINARY = File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__).freeze

  def setup
    @checker = Queneau::Lean::Checker.new(BINARY)
    @review = CopAudit::Conditions.new(@checker)
  end

  def teardown
    @checker&.finish!
  ensure
    @checker&.close
  end

  def test_conditions_are_not_verdicts
    before = QUERY
    after = before.sub('&.', '.')
    result = @review.review('demo.rb', before, after)
    assert_equal 'pending', result.fetch(:status)
    assert_equal 'ISeq', result.fetch(:reason)
    assert_equal 'ibf', result.fetch(:origin)
    assert_equal Digest::SHA256.hexdigest(before), result.dig(:inputs, :before)
    assert_equal Digest::SHA256.hexdigest(after), result.dig(:inputs, :after)
    question = result.fetch(:unresolved).fetch(0)
    assert_equal 'non-nil', question.fetch('required')
    assert_equal [1, 1, [0, 1], 'current_user', 28, 0],
                 question.fetch('site').values_at('record', 'pc', 'route', 'method', 'flags', 'argc')
    assert_equal 0, @checker.stats.fetch(:lean_changed_iseqs)
  end

  def test_measuring_a_fixed_pair_records_the_identity_and_the_actual_dependency
    Dir.mktmpdir do |dir|
      laws = File.join(dir, 'laws')
      input = File.join(dir, 'pair.jsonl')
      File.write(laws, "non-nil:current_user\nnon-nil:other\n")
      sample = { id: 9, line: 'all_mode', path: 'demo.rb', cop: 'Example/Guard', versions: [QUERY, QUERY.delete('&')] }
      File.write(input, JSON.generate(sample))
      result = CopAudit::SnapshotCapture.new('fixture', BINARY, laws).run(input)
      buffer = StringIO.new
      result.write(buffer)
      buffer.rewind
      loaded = CopAudit::Snapshot.read(buffer)
      assert_empty loaded.compare(loaded)[:changes]
      row = JSON.parse(buffer.string.lines[1])
      assert_equal Digest::SHA256.hexdigest(QUERY), row['before']
      assert_equal Digest::SHA256.hexdigest(QUERY.delete('&')), row['after']
      assert_equal 'held', row.dig('plain', 'status')
      assert_equal 'matched', row.dig('declared', 'status')
      assert_equal ['non-nil:current_user'], row.dig('declared', 'proof', 'assume')
    end
  end

  def test_distinguish_a_source_check_a_proof_and_an_unsupported_edit
    guarded = 'def f(x); x&.name if x; end'
    result = @review.review('a.rb', guarded, guarded.delete('&'))
    assert_equal 'matched', result[:status]
    assert_equal 'prism_guards', result[:matched_by]
    result = @review.review('a.rb', QUERY, "#{QUERY.delete('&')} # added")
    assert_equal 'blocked', result[:status]
    assert_equal 'comments', result[:reason]
    result = @review.review('a.rb', QUERY.sub('current_user&.', 'current_user && current_user.'), QUERY)
    assert_equal 'unsupported', result[:status]
    assert_empty result[:unresolved]
    result = @review.review('a.rb', "#{QUERY}; def g; 1; end", "#{QUERY.delete('&')}; def g; 2; end")
    assert_equal 'unsupported', result[:status]
  end

  def test_same_name_different_receiver_on_the_same_line
    source = 'def f(a,b); a.current_user; b.current_user&.name; end'
    q = ask(source).fetch('conditions').fetch(0)
    site = q.fetch('site')
    assert_equal [1, 7, [0, 2, 4, 5, 7], 16, 0], site.values_at('record', 'pc', 'route', 'flags', 'argc')
    [source, source.delete('&')].zip(%w[Before After]) do |text, side|
      method = Ruby::Prism.parse(text).value.statements.body.first
      first, use = method.body.body
      assert_equal method.node_id, site.fetch("root#{side}")
      assert_equal use.receiver.node_id, site.fetch("node#{side}")
      refute_equal first.node_id, site.fetch("node#{side}")
    end
    assert_equal 'non-nil', q.fetch('required')
    assert_predicate site, :frozen?
  end

  def test_issued_site_and_condition_must_match
    %w[record pc rootBefore rootAfter nodeBefore nodeAfter flags argc].each do |key|
      refute answer(ask) { |row| row['site'][key] += 1 }, key
    end
    refute answer(ask) { |row| row['site']['method'] = 'another_user' }
    refute answer(ask) { |row| row['site']['route'] = [1] }
    refute answer(ask) { |row| row['given'] = 'non-false' }
    refute answer(ask) { |row| row['given'] = 'unknown' }
    assert answer(ask) { |row| row['given'] = 'truthy' }
    assert answer(ask)
  end

  def test_mri_and_prism_identify_the_same_operation
    # Compare MRI's node table independently of the binary reader. The
    # prefix here has one linear route, even with a discarded first send.
    ['a; b.current_user&.name', 'current_user&.name', 'self.current_user&.name',
     'p("猫"); current_user&.name', 'next_user(x)&.name'].each do |source|
      site = ask(source).fetch('conditions').fetch(0).fetch('site')
      [source, source.delete('&')].zip(%w[Before After]).each do |text, side|
        image = RubyVM::InstructionSequence.compile_prism(text).to_a
        index = site.fetch('route').size - 1
        call = image.last.grep(Array).fetch(index).fetch(1)
        assert_equal image[4][:node_ids].fetch(index), site.fetch("node#{side}")
        assert_equal image[4][:node_id], site.fetch("root#{side}")
        assert_equal [call[:mid].to_s, call[:orig_argc], call[:flag]], site.values_at('method', 'argc', 'flags')
        node = Ruby::Prism.parse(text).value.statements.body.last.receiver
        assert_equal node.node_id, site.fetch("node#{side}")
      end
    end
  end

  def test_false_and_nil_are_different
    before = 'def f; x = current_user; x && x.name; end'
    after = before.sub('x && x.', 'x&.')
    msg = ask(before, after)
    assert_equal 'non-false', msg.dig('conditions', 0, 'required')
    refute answer(msg) { |row| row['given'] = 'non-nil' }
    assert answer(ask(before, after))
  end

  def test_all_changed_methods_must_be_accounted_for
    text = "#{QUERY}; def g; current_user&.age; end"
    msg = ask(text)
    assert_equal([1, 2], msg['conditions'].map { |q| q.dig('site', 'record') })
    replies = answers(msg)
    [[], replies.take(1), replies.reverse, replies * 2, replies.take(1) * 2].each do |incorrect|
      refute @checker.confirm_conditions(ask(text).fetch('ticket'), incorrect)
    end
    assert answer(ask(text))
  end

  def test_a_ticket_is_valid_for_one_response_and_one_comparison
    msg = ask
    assert answer(msg)
    refute answer(msg)
    refute answer(ask) { ask }
    refute answer(ask) { @review.review('a.rb', '1', ' 1') }
    refute answer(ask) { ask("#{QUERY} ") }
    refute answer(ask) { ask(QUERY, "#{QUERY.delete('&')} ") }
    refute answer(ask) { ask(path: 'other.rb') }
    refute answer(ask) { ask(snapshot: 'another workspace') }
    msg = ask
    refute @checker.confirm_conditions(msg['ticket'].merge('scope' => '0' * 64), answers(msg))
    refute answer(msg)
    assert answer(ask)
  end

  def test_only_unproved_records_may_receive_an_answer
    text = "#{QUERY}; def g(x); x&.name if x; end; def h; other&.age; end; def i(x); x&.age if x; end"
    msg = ask(text)
    assert_equal [2, 4], msg.fetch('internal')
    assert_equal([1, 3], msg.fetch('conditions').map { |q| q.dig('site', 'record') })
    assert answer(msg)
    replies = answers(msg)
    forged = replies.first.merge('site' => replies.first['site'].merge('record' => 2))
    [[forged, replies.last], [replies.first, forged, replies.last], replies.take(1)].each do |wrong|
      refute @checker.confirm_conditions(ask(text).fetch('ticket'), wrong)
    end
    guarded = 'def g(x); x&.name if x; end; def h(y); y&.name if y; end'
    assert_equal 'unsupported', ask(guarded).fetch('status')
  end

  def test_internal_records_must_be_ordered_and_disjoint_from_pending_sites
    msg = ask("#{QUERY}; def g(x); x&.name if x; end")
    id, scope = msg.fetch('ticket').values_at('request', 'scope')
    assert_raises(Queneau::Error) { @checker.send(:parse_conditions, "#{id}:#{msg.to_json}", id, scope) }
    [nil, [], [false], ['2'], [2.0], [-1], [2, 2], [3, 2], [1], [1, 2]].each do |bad|
      invalid = msg.merge('internal' => bad)
      assert_raises(Queneau::Error) do
        @checker.send(:parse_conditions, "#{id}:#{invalid.to_json}", id, scope, guards: true)
      end
    end
  end

  def test_the_scope_binds_both_sources_the_path_and_the_snapshot
    tickets = [ask, ask, ask(" #{QUERY}"), ask(QUERY, " #{QUERY.delete('&')}"), ask(path: 'other.rb'),
               ask(snapshot: 'updated')].map { |message| message.fetch('ticket') }
    assert_equal 5, tickets.map { |ticket| ticket['scope'] }.uniq.length
    assert_equal 6, tickets.map { |ticket| ticket['request'] }.uniq.length
    refute @checker.confirm_conditions(tickets.last.merge('scope' => tickets.first.fetch('scope')), [])
  end

  def test_malformed_or_reordered_replies_fail_closed
    msg = ask
    id, scope = msg.fetch('ticket').values_at('request', 'scope')
    malformed = [nil, {}, msg.merge('conditions' => []), msg.merge('conditions' => [nil]),
                 msg.merge('conditions' => msg['conditions'] * 2), msg.merge('ticket' => {})]
    malformed.each do |item|
      assert_raises(Queneau::Error) { @checker.send(:parse_conditions, "#{id}:#{item.to_json}", id, scope) }
    end
    assert_raises(Queneau::Error) { @checker.send(:parse_conditions, "#{id}:?", id, scope) }
    assert_raises(Queneau::Error) { @checker.send(:parse_conditions, "0:#{msg.to_json}", id, scope) }
  end

  def test_keyword_names_and_slots_must_arrive_in_a_complete_request
    msg = ask('class Session; def lookup(id:); id; end; def label(id:); lookup(id: id)&.name; end; end')
    original = msg.fetch('conditions').first.fetch('site')
    assert_equal ['id'], original.fetch('keywords')
    assert_equal [1], original.fetch('forwarded').fetch('slots')
    id, scope = msg.fetch('ticket').values_at('request', 'scope')
    changes = [{ 'keywords' => [] }, { 'flags' => 20 }, { 'keywords' => [nil] }, { 'keywords' => 'id' },
               { 'keywords' => %w[id id] }, { 'keywords' => %w[id other] }, { 'forwarded' => {} }]
    [{ 'inputKeywords' => nil }, { 'inputKeywords' => ['other'] }, { 'slots' => [-1] },
     { 'parameters' => [] }].each do |bad|
      changes << { 'forwarded' => original.fetch('forwarded').merge(bad) }
    end
    changes.each do |bad|
      altered = msg.merge('conditions' => [msg['conditions'].first.merge('site' => original.merge(bad))])
      assert_raises(Queneau::Error) { @checker.send(:parse_conditions, "#{id}:#{altered.to_json}", id, scope) }
    end
  end

  def test_literal_blocks_identify_their_child_and_both_source_nodes
    text = 'class Session; def lookup(id, &cb); cb.call; end; def label(id); lookup(id) { :missing }&.name; end; end'
    changed = text.sub('&.', '.')
    site = ask(text, changed).fetch('conditions').first.fetch('site')
    row = site.fetch('forwarded')
    assert_equal 'cb', row.fetch('blockParameter')
    [text, changed].zip(%w[Before After]) do |source, side|
      method = Ruby::Prism.parse(source).value.statements.body.first.body.body.last
      assert_equal method.body.body.first.receiver.block.node_id, row.fetch("block#{side}")
    end
    check_invalid_child(site, row)
    changed = changed.sub(':missing', ':other')
    assert_equal 'unsupported', ask(text, changed).fetch('status')
  end

  private

  def check_invalid_child(site, row)
    changes = [{ 'block' => -1 }, { 'block' => site['record'] }, { 'flags' => 20 }, { 'block' => nil }]
    [{ 'blockParameter' => 1 }, { 'blockParameter' => 'id' }, { 'blockBefore' => nil },
     { 'blockAfter' => 0 }].each do |bad|
      changes << { 'forwarded' => row.merge(bad) }
    end
    changes.each { |bad| refute Queneau::Lean::CallSite.valid?(site.merge(bad)), bad.inspect }
    refute Queneau::Lean::CallSite.valid?(site.except('block'))
    refute Queneau::Lean::CallSite.valid?(site.except('block').merge('flags' => 20))
  end

  def ask(before = QUERY, after = before.delete('&'), path: 'example.rb', snapshot: nil)
    packet = Queneau::Lean::Candidate.new(before, path, **CopAudit::Conditions::POLICY).compare(after)
    inputs = Queneau::Lean::Inputs.identify(path, before, after)
    @checker.conditions(packet, inputs, snapshot: snapshot)
  end

  def answers(msg)
    msg.fetch('conditions').map do |q|
      { 'site' => q.fetch('site').dup, 'given' => q.fetch('required') }
    end
  end

  def answer(msg)
    replies = answers(msg)
    yield replies.first if block_given?
    @checker.confirm_conditions(msg.fetch('ticket'), replies)
  end
end
