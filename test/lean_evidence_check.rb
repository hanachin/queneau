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

  private

  def accepted?(**)
    ticket, answers = prepare(**)
    yield answers.first if block_given?
    @checker.accept_evidence?(ticket, answers)
  end

  def prepare(source: INPUT, owner: 'Session', grants: [GRANT])
    text = source.delete('&')
    packet = Queneau::Lean::Candidate.new(source, 'a.rb', compare_line_numbers: true,
                                                          compare_local_variable_names: true, sources: %w[iseq flow])
                                     .compare(text)
    inputs = Queneau::Lean::Inputs.identify('a.rb', source, text)
    query = @checker.conditions(packet, inputs, snapshot: [LEFT, RIGHT])
    sites = query.fetch('conditions').map { |question| question.fetch('site') }
    ticket = query.fetch('ticket')
    destinations = sites.map { |site| { site: site, owner: owner } }
    @checker.bind_evidence(ticket, before: LEFT, after: RIGHT, targets: destinations, grants: grants)
    replies = sites.map do |site|
      { 'site' => site.dup, 'before' => { 'grant' => GRANT.dup, 'context' => LEFT },
        'after' => { 'grant' => GRANT.dup, 'context' => RIGHT } }
    end
    [ticket, replies]
  end
end
