# frozen_string_literal: true

module Queneau
  module Lean
    # Identifies the two sources independently of MRI's IBF source_hash.
    # Lean holds on to both actual images until the next message.
    Inputs = Data.define(:path, :before, :after) do
      def self.identify(path, original, replacement)
        new(path.dup.freeze, Digest::SHA256.hexdigest(original).freeze, Digest::SHA256.hexdigest(replacement).freeze)
      end

      def scope(snapshot)
        Digest::SHA256.hexdigest(JSON.generate([path, before, after, snapshot]))
      end
    end

    # One question per changed method. A request never counts as a match.
    # The caller is responsible for establishing the returned premises.
    module Conditions
      LIMIT = 1 << 20
      NUMBERS = %w[record pc rootBefore rootAfter nodeBefore nodeAfter flags argc].freeze
      RETURNS = %w[non-nil non-false truthy].freeze

      def conditions(packet, inputs, snapshot: nil)
        left = packet.before
        right = packet.after
        scope = inputs.scope(snapshot)
        id = @sequence += 1
        header = [id, 'ask', left.bytes.bytesize, left.stamp, right.bytes.bytesize, right.stamp, scope]
        raw = exchange(header, left.bytes, right.bytes)
        parse_conditions(raw, id, scope)
      end

      def confirm_conditions(ticket, answers)
        deliver('confirm', "scoped:#{answers.size}", ticket: ticket, answers: answers) && answers.any?
      end

      # The adapter cannot add a destination or issue its own grants.
      def bind_evidence(ticket, **policy)
        deliver('bind', 'bound', ticket: ticket, **policy)
      end

      def accept_evidence?(ticket, claims)
        @checks += 1
        accepted = deliver('submit', "trusted:#{claims.size}", ticket: ticket, claims: claims)
        return false unless accepted && claims.any?

        @changed += claims.size
        true
      end

      # Optional details, never a replacement for a verdict. Lean keeps a
      # separate size budget for explanations of large, branching methods.
      def guard_paths(packet, preserve: false)
        left = packet.before
        right = packet.after
        id = @sequence += 1
        header = [id, 'paths', preserve ? 1 : 0, left.bytes.bytesize, left.stamp, right.bytes.bytesize, right.stamp]
        parse_paths(exchange(header, left.bytes, right.bytes), id)
      end

      private

      def deliver(command, expected, **details)
        data = JSON.generate(details)
        return false if data.bytesize > LIMIT

        id = @sequence += 1
        case exchange([id, command, data.bytesize], data)
        when "#{id}:no" then false
        when "#{id}:#{expected}" then true
        else raise Error, 'invalid Lean discharge reply'
        end
      end

      def parse_paths(raw, id)
        token, json = raw.split(':', 2)
        raise Error, 'unexpected Lean path request' unless token == id.to_s && json

        message = JSON.parse(json, freeze: true)
        return if message == { 'status' => 'unavailable' }
        if message.is_a?(Hash) && message['status'] == 'checked' && message['facts'].is_a?(Array)
          return message['facts']
        end

        raise Error, 'invalid Lean guard explanation'
      rescue JSON::ParserError
        raise Error, 'malformed Lean guard explanation'
      end

      def exchange(header, *bodies)
        @input.write("#{header.join(' ')}\n", *bodies)
        reply(LIMIT)
      rescue IO::TimeoutError
        raise Error, 'Lean checker timed out'
      rescue SystemCallError, IOError => e
        raise Error, "Lean checker failed: #{e.message}"
      end

      def parse_conditions(raw, id, scope)
        token, json = raw.split(':', 2)
        raise Error, 'unexpected Lean request number' unless token == id.to_s && json

        message = JSON.parse(json, freeze: true)
        ticket = { 'request' => id, 'scope' => scope }
        return message if message == { 'status' => 'unsupported', 'ticket' => ticket }
        return message if message.is_a?(Hash) && message['ticket'] == ticket &&
                          message['status'] == 'pending' && valid_questions?(message['conditions'])

        raise Error, 'invalid Lean conditions'
      rescue JSON::ParserError
        raise Error, 'malformed Lean conditions'
      end

      def valid_questions?(questions)
        return false unless questions.is_a?(Array) && !questions.empty?
        return false unless questions.all? do |question|
          question.is_a?(Hash) && RETURNS.include?(question['required']) && valid_site?(question['site'])
        end

        questions.each_cons(2).all? { |a, b| a['site']['record'] < b['site']['record'] }
      end

      def valid_site?(site)
        return false unless site.is_a?(Hash) && site['method'].is_a?(String) && !site['method'].empty?
        return false unless NUMBERS.all? { |key| site[key].is_a?(Integer) && site[key] >= 0 }

        valid_route?(site['route'], site['pc'])
      end

      def valid_route?(route, offset)
        route.is_a?(Array) && route.first.eql?(0) && route.last == offset &&
          route.all? { |i| i.is_a?(Integer) && i >= 0 }
      end
    end
  end
end
