# frozen_string_literal: true

module Queneau
  module Lean
    # Keep the exact images selected by the successful comparison. Some
    # modes use generic instructions, others require specialized ones.
    Proof = Data.define(:before, :after, :flags, :changed) do
      def site_mode?
        flags >= Checker::STRING_CONVERSION && flags != Assumptions::PRESERVED_STACK
      end

      def key
        [flags, changed, before.stamp, Digest::SHA256.digest(before.bytes),
         after.stamp, Digest::SHA256.digest(after.bytes)]
      end
    end

    # Only used by a second, diagnostic process after a verdict. A site
    # inventory can propose names, but never establishes their sufficiency.
    module Replay
      def hypothesis(path, before, after)
        a = Binary.compile(before, path, specialized_instruction: false)
        b = Binary.compile(after, path, specialized_instruction: false)
        id = @sequence += 1
        header = [id, 'hypothesis', a.bytes.bytesize, a.stamp, b.bytes.bytesize, b.stamp]
        message = diagnostic(exchange(header, a.bytes, b.bytes), id)
        return if message == { 'status' => 'unavailable' }
        if message['status'] == 'hypothetical' && valid_sites?(message['sites'])
          return { source: 'repeated-read', sites: message['sites'] }
        end

        raise Error, 'invalid Lean hypothesis'
      rescue SyntaxError
        nil
      end

      def difference(packet)
        left = packet.before
        right = packet.after
        id = @sequence += 1
        header = [id, 'delta', packet.flags.to_i & 3, left.bytes.bytesize, left.stamp, right.bytes.bytesize,
                  right.stamp]
        message = diagnostic(exchange(header, left.bytes, right.bytes), id)
        return if message == { 'status' => 'unavailable' }
        return message['difference'] if message['status'] == 'different' && message['difference'].is_a?(Hash)

        raise Error, 'invalid Lean difference'
      end

      def sufficient(proofs)
        probe_composed! if proofs.any? { |proof| proof.flags == Checker::COMPOSED }
        original = @args.uniq
        subset = suggested(proofs, original)
        keep = subset && succeeds?(proofs, subset) ? subset : original
        loop do
          reduced = discard(proofs, keep, keep)
          break if reduced == keep

          keep = reduced
        end
        raise Error, 'cannot replay the selected Lean comparison' unless succeeds?(proofs, keep)

        keep
      end

      def sites(proof, args)
        return unless proof.site_mode?

        a = proof.before
        b = proof.after
        flags = proof.flags
        id = @sequence += 1
        header = [id, 'sites', flags, a.bytes.bytesize, a.stamp, b.bytes.bytesize, b.stamp]
        header.concat(args - ['preserved-stack'])
        parse_sites(exchange(header, a.bytes, b.bytes), id, proof.changed)
      end

      private

      def parse_sites(raw, id, count)
        message = diagnostic(raw, id)
        return if message == { 'status' => 'unavailable' }
        if message['status'] == 'checked' && message['changed'] == count && valid_sites?(message['sites'])
          return message['sites']
        end

        raise Error, 'invalid Lean site explanation'
      end

      def diagnostic(raw, id)
        token, json = raw.split(':', 2)
        raise Error, 'unexpected Lean diagnostic request' unless token == id.to_s && json

        message = JSON.parse(json, freeze: true)
        raise Error, 'invalid Lean diagnostic' unless message.is_a?(Hash)

        message
      rescue JSON::ParserError
        raise Error, 'malformed Lean diagnostic'
      end

      def valid_sites?(rows)
        rows.is_a?(Array) && rows.any? && rows.all? do |row|
          row.is_a?(Hash) && row['record'].is_a?(Integer) && row['record'] >= 0 &&
            row['requires'].is_a?(Array) && row['requires'].all?(String)
        end
      end

      # Many files use one or two of a large set of declarations. Try a
      # small candidate before falling back to removing whole groups.
      def suggested(proofs, original)
        return if original.size < 8

        names = proofs.flat_map do |proof|
          rows = sites(proof, original)
          return nil unless rows

          rows.flat_map { |row| row.fetch('requires') }
        end
        original & names
      end

      # Removing a declaration can make an earlier removal possible (e.g.
      # number:x requires numeric-predicates). Prefer earlier alternatives.
      def discard(proofs, keep, group)
        return keep if group.empty? || (group == keep && group.size == 1)

        fewer = keep - group
        return fewer if !fewer.empty? && succeeds?(proofs, fewer)
        return keep if group.size == 1

        half = group.size / 2
        discard(proofs, discard(proofs, keep, group.drop(half)), group.take(half))
      end

      def succeeds?(proofs, args)
        modes = enabled_modes(args)
        proofs.all? do |proof|
          modes.include?(proof.flags) && query(proof.before, proof.after, proof.flags, args) == proof.changed
        end
      end

      def enabled_modes(args)
        additional_checks(args)
      rescue Error
        # A syntactically incomplete subset cannot be used on its own.
        []
      end
    end
  end
end
