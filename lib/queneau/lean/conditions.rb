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

    # One question per changed method still needing a postcondition.
    # A request never counts as a match.
    # The caller is responsible for establishing the returned premises.
    module Conditions
      LIMIT = 1 << 20
      RETURNS = %w[non-nil non-false truthy].freeze

      def conditions(packet, inputs, snapshot: nil)
        left = packet.before
        right = packet.after
        scope = inputs.scope(snapshot)
        id = @sequence += 1
        guards = packet.sources.include?('guards')
        header = [id, guards ? 'ask-guards' : 'ask', left.bytes.bytesize, left.stamp,
                  right.bytes.bytesize, right.stamp, scope]
        raw = exchange(header, left.bytes, right.bytes)
        parse_conditions(raw, id, scope, guards: guards)
      end

      def confirm_conditions(ticket, answers)
        deliver('confirm', "scoped:#{answers.size}", ticket: ticket, answers: answers) && answers.any?
      end

      # The adapter cannot add a destination or issue its own grants.
      def bind_evidence(ticket, **policy)
        deliver('bind', 'bound', ticket: ticket, **policy)
      end

      def accept_evidence?(ticket, claims, internal: [])
        @checks += 1
        accepted = deliver('submit', "trusted:#{claims.size}", ticket: ticket, claims: claims)
        return false unless accepted && claims.any?

        @changed += claims.size + internal.size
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

      def parse_conditions(raw, id, scope, guards: false)
        token, json = raw.split(':', 2)
        raise Error, 'unexpected Lean request number' unless token == id.to_s && json

        message = JSON.parse(json, freeze: true)
        ticket = { 'request' => id, 'scope' => scope }
        return message if message == { 'status' => 'unsupported', 'ticket' => ticket }
        return message if message.is_a?(Hash) && message['ticket'] == ticket && valid_pending?(message, guards)

        raise Error, 'invalid Lean conditions'
      rescue JSON::ParserError
        raise Error, 'malformed Lean conditions'
      end

      def valid_pending?(message, guards)
        questions = message['conditions']
        return false unless message['status'] == 'pending' && valid_questions?(questions)
        return true unless message.key?('internal')

        guards && valid_internal?(message['internal'], questions)
      end

      def valid_internal?(rows, questions)
        return false unless rows.is_a?(Array) && !rows.empty? && rows.all? { |i| CallSite.index?(i) }

        rows.each_cons(2).all? { |a, b| a < b } && !rows.intersect?(questions.map { |q| q['site']['record'] })
      end

      def valid_questions?(questions)
        return false unless questions.is_a?(Array) && !questions.empty?
        return false unless questions.all? do |question|
          question.is_a?(Hash) && RETURNS.include?(question['required']) && CallSite.valid?(question['site'])
        end

        questions.each_cons(2).all? { |a, b| a['site']['record'] < b['site']['record'] }
      end
    end

    # Reject malformed addresses before any type provider sees them.
    # Lean checks the actual contents again when a reply arrives.
    module CallSite
      NUMBERS = %w[record pc rootBefore rootAfter nodeBefore nodeAfter flags argc].freeze

      module_function

      def valid?(site)
        return false unless site.is_a?(Hash) && site['method'].is_a?(String) && !site['method'].empty?
        return false unless NUMBERS.all? { |key| index?(site[key]) }
        return false unless valid_keys?(site) && valid_forwarding?(site['forwarded'], site['argc'])

        valid_block?(site) && valid_route?(site['route'], site['pc'])
      end

      def valid_block?(site)
        row = site['forwarded']
        unless site.key?('block')
          return false if [0, 4].include?(site['flags'])

          return !row || row.slice('blockBefore', 'blockAfter', 'blockParameter').empty?
        end

        return false unless index?(site['block']) && site['block'] > site['record']
        return false unless [0, 4, 36].include?(site['flags']) && site['argc'].positive?

        !row || valid_child?(row)
      end

      def valid_child?(row)
        return false unless %w[blockBefore blockAfter].all? { |k| index?(row[k]) && row[k].positive? }
        return true unless row.key?('blockParameter')

        name = row['blockParameter']
        name.is_a?(String) && !name.empty? && !row['parameters'].include?(name)
      end

      def valid_keys?(site)
        return !site.key?('keywords') unless site['flags'] == 36

        keys = site['keywords']
        names?(keys) && keys.any? && keys.length <= site['argc']
      end

      def names?(values)
        values.is_a?(Array) && values.uniq == values && values.all? { |v| v.is_a?(String) && !v.empty? }
      end

      def valid_forwarding?(row, argc)
        return true if row.nil?
        return false unless row.is_a?(Hash) && argc.positive?
        return false unless %w[inputs parameters].all? { |k| names?(row[k]) && row[k].length == argc }

        keys = row['inputKeywords']
        names?(keys) && row['inputs'].last(keys.length) == keys && slots?(row['slots'], argc)
      end

      def slots?(slots, argc)
        slots.is_a?(Array) && slots.size == argc && slots.uniq == slots && slots.all? { |i| index?(i) }
      end

      def index?(value)
        value.is_a?(Integer) && value >= 0
      end

      def valid_route?(route, offset)
        route.is_a?(Array) && route.first.eql?(0) && route.last == offset &&
          route.all? { |i| index?(i) }
      end
    end
  end
end
