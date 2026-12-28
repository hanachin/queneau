# frozen_string_literal: true

require_relative 'test_helper'

class LeanEvidenceTest < Minitest::Test
  CHECKER = File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__).freeze
  INPUT = 'class Session; def label; current_user&.name; end; end'
  LEFT = Digest::SHA256.hexdigest(INPUT).freeze
  RIGHT = Digest::SHA256.hexdigest(INPUT.delete('&')).freeze
  GRANT = { 'origin' => 'example', 'owner' => 'Session', 'method' => 'current_user', 'property' => 'non-nil' }.freeze

  def setup
    @checker = Queneau::Lean::Checker.new(CHECKER)
  end

  def teardown
    @checker&.finish!
  ensure
    @checker&.close
  end

  def test_different_origins_locations_and_versions_cannot_share_an_answer
    assert accepted?
    %w[before after].each do |side|
      refute(accepted? { |reply| reply[side]['context'] = '0' * 64 })
      refute(accepted? { |reply| reply[side]['grant']['origin'] = 'another-tool' })
      refute(accepted? { |reply| reply[side]['grant']['owner'] = 'Other' })
      refute(accepted? { |reply| reply[side]['grant']['method'] = 'name' })
      refute(accepted? { |reply| reply[side]['grant']['property'] = 'truthy' })
      refute(accepted? { |reply| reply.delete(side) })
    end
    refute(accepted? { |reply| reply['site']['nodeAfter'] += 1 })
    refute(accepted? { |reply| reply['site']['nodeBefore'] += 1 })
    refute(accepted? { |reply| reply['site']['record'] += 1 })
    refute(accepted? { |reply| reply['site']['pc'] += 1 })
    refute accepted?(grants: [])
    refute accepted?(grants: [GRANT.merge('origin' => 'other')])
    refute accepted?(grants: [GRANT.merge('property' => 'non-false')])
    refute accepted?(owner: 'Other')
    refute(accepted? { |reply| reply.replace('grant' => GRANT) })
  end

  def test_single_use_even_when_the_first_packet_was_invalid
    ticket, answers = prepare
    assert @checker.accept_evidence?(ticket, answers)
    refute @checker.accept_evidence?(ticket, answers)
    ticket, answers = prepare
    refute @checker.accept_evidence?(ticket, [])
    refute @checker.accept_evidence?(ticket, answers)
    ticket, answers = prepare
    newer, = prepare
    refute @checker.accept_evidence?(ticket, answers)
    refute @checker.accept_evidence?(newer, answers)
  end

  def test_a_claim_must_exist_for_every_issued_site_exactly_once
    before = INPUT.sub('; end; end', '; end; def second; current_user&.age; end; end')
    ticket, answers = prepare(source: before)
    assert_equal 2, answers.length
    assert @checker.accept_evidence?(ticket, answers)
    refute @checker.accept_evidence?(prepare(source: before).first, answers.take(1))
    refute @checker.accept_evidence?(prepare(source: before).first, answers.reverse)
    refute @checker.accept_evidence?(prepare(source: before).first, answers.take(1) * 2)
  end

  def test_receiver_and_arity_belong_to_the_authority_check
    %w[other.current_user current_user(42)].each do |expression|
      before = INPUT.sub('current_user', expression)
      refute accepted?(source: before)
    end
  end

  def test_the_grant_and_the_target_must_match_the_real_argument_site
    assert accepted?(**forwarded)
    refute accepted?(**forwarded(owner: 'Other'))
    refute accepted?(**forwarded(method: 'lookup'))
    refute accepted?(**forwarded(method: 'lookup/2'))
    refute accepted?(**forwarded(method: 'other/1'))
    refute accepted?(**forwarded(source: 'id = 1; lookup(id)'))
    refute accepted?(**forwarded(source: 'lookup(42)'))
    refute accepted?(**forwarded(source: 'lookup(self)'))
  end

  def test_a_forged_argument_witness_cannot_replace_the_instructions
    { 'klass' => 99, 'definition' => 0, 'owner' => 'Other', 'caller' => 'wrong',
      'inputs' => ['x'], 'parameters' => ['other'], 'slots' => [1],
      'rootBefore' => 0, 'rootAfter' => 0 }.each do |key, forged|
      altered = accepted?(**forwarded) do |reply|
        site = reply.fetch('site')
        site['forwarded'] = site.fetch('forwarded').merge(key => forged)
      end
      refute altered, key
    end
    refute(accepted?(**forwarded) { |reply| reply['site'].delete('forwarded') })
  end

  def test_the_actual_keyword_must_match_the_declaration_grant_and_report
    call = forwarded(method: 'lookup/0/kw/id', source: 'lookup(id: id)')
    refute accepted?(**call)
    call[:source] = call.fetch(:source).sub('def lookup(id)', 'def lookup(id:)')
    assert accepted?(**call)
    refute(accepted?(**call) { |reply| reply['site']['keywords'] = ['other'] })
    refute(accepted?(**call) { |reply| reply['site'].delete('keywords') })
    refute(accepted?(**call) { |reply| reply['site']['flags'] = 20 })
    %w[lookup/1 lookup/0/kw/other lookup/1/kw/id].each do |key|
      wrong = call.fetch(:supplied).merge('method' => key)
      refute accepted?(**call, supplied: wrong, grants: [wrong]), key
    end
    refute accepted?(**call, source: call.fetch(:source).sub('id: id', 'other: id'))
  end

  def test_a_claim_is_bound_to_the_actual_block_and_child_on_both_sides
    call = forwarded(method: 'lookup/1/block', source: 'lookup(id) { :missing }')
    assert accepted?(**call)
    %w[lookup/1 lookup/2/block lookup/0/block/kw/id].each do |key|
      wrong = call.fetch(:supplied).merge('method' => key)
      refute accepted?(**call, supplied: wrong, grants: [wrong]), key
    end
    refute(accepted?(**call) { |reply| reply['site']['block'] += 1 })
    refute(accepted?(**call) { |reply| reply['site'].delete('block') })
    refute(accepted?(**call) { |reply| reply['site']['flags'] = 20 })
    %w[blockBefore blockAfter blockParameter].each do |key|
      value = key == 'blockParameter' ? 'cb' : 0
      refute(accepted?(**call) do |reply|
        site = reply.fetch('site')
        site['forwarded'] = site.fetch('forwarded').merge(key => value)
      end)
    end
    refute accepted?(**forwarded(method: 'lookup/1/block'))
  end

  def test_a_grant_cannot_take_over_a_record_proved_with_its_own_branch
    text = INPUT.sub('; end; end', '; end; def another(x); x&.name if x; end; end')
    fixture = { source: text, sources: %w[iseq flow guards] }
    ticket, claims, internal = prepare(**fixture)
    assert_equal 1, claims.size
    assert_equal 1, internal.size
    assert @checker.accept_evidence?(ticket, claims, internal: internal)
    assert_equal 2, @checker.stats.fetch(:lean_changed_iseqs)
    forged = claims.first.merge('site' => claims.first.fetch('site').merge('record' => internal.first))
    [[forged], [*claims, forged], []].each do |wrong|
      refute @checker.accept_evidence?(prepare(**fixture).first, wrong, internal: internal)
    end
  end

  private

  def forwarded(owner: 'Session', method: 'lookup/1', source: 'lookup(id)')
    grant = GRANT.merge('owner' => owner, 'method' => method)
    input = "class Session; def lookup(id); id; end; def label(id); #{source}&.name; end; end"
    { owner: owner, grants: [grant], supplied: grant, source: input }
  end

  def accepted?(**)
    ticket, answers = prepare(**)
    yield answers.first if block_given?
    @checker.accept_evidence?(ticket, answers)
  end

  def prepare(source: INPUT, owner: 'Session', grants: [GRANT], supplied: GRANT, sources: %w[iseq flow])
    text = source.delete('&')
    packet = Queneau::Lean::Candidate.new(source, 'a.rb', compare_line_numbers: true,
                                                          compare_local_variable_names: true, sources: sources)
                                     .compare(text)
    inputs = Queneau::Lean::Inputs.identify('a.rb', source, text)
    query = @checker.conditions(packet, inputs, snapshot: [LEFT, RIGHT])
    sites = query.fetch('conditions').map { |question| question.fetch('site') }
    ticket = query.fetch('ticket')
    destinations = sites.map { |site| { site: site, owner: owner } }
    @checker.bind_evidence(ticket, before: LEFT, after: RIGHT, targets: destinations, grants: grants)
    replies = sites.map do |site|
      { 'site' => site.dup, 'before' => { 'grant' => supplied.dup, 'context' => LEFT },
        'after' => { 'grant' => supplied.dup, 'context' => RIGHT } }
    end
    [ticket, replies, query.fetch('internal', [])]
  end
end
