# frozen_string_literal: true

module Queneau
  # Resolve both endpoints once. Only the stored Git objects participate in
  # verification, regardless of the checkout, commit messages or RuboCop config.
  class CommitHistory
    def initialize(repo)
      @repo = repo
    end

    def verify(target, mode:, pool:, **settings)
      pairs = comparisons(target, mode)
      pairs.each do |commit, base|
        matches = {}
        paths = @repo.verify_trees(base, commit, pool: pool, **settings) { |path, match| matches[path] = match }
        yield({ event: 'verified', mode: mode, base: base, commit: commit, paths: paths, matched_by: matches,
                **settings, **pool.mode, **(pool.explainer&.take || {}) })
      rescue Explanation::Rejected => e
        raise Explanation::Rejected.new("#{base}..#{commit}: #{e.message}", **e.row,
                                        mode: mode, base: base, commit: commit)
      rescue Error => e
        raise Error, "#{base}..#{commit}: #{e.message}"
      end
    end

    private

    def comparisons(target, mode)
      if target.nil? || target == 'HEAD'
        tip = @repo.resolve('HEAD')
        return [[tip, @repo.parent(tip)]]
      end

      base, separator, tip = target.partition('..')
      tip = 'HEAD' if separator.empty?
      if base.empty? || tip.empty? || tip.start_with?('.') || tip.include?('..')
        raise Error, 'expected BASE or BASE..TIP'
      end

      base = @repo.resolve(base)
      tip = @repo.resolve(tip)
      pairs = history(base, tip)
      mode == 'all' ? [[tip, base]] : pairs
    end

    def history(base, tip)
      raise Error, 'empty verification range' if base == tip

      pairs = @repo.git('rev-list', '--first-parent', '--parents', "#{base}..#{tip}", '--').lines.map(&:split)
      # Subtracting a side branch can stop at a shared ancestor instead of base.
      raise Error, "#{base} is not a first-parent ancestor of #{tip}" unless pairs.last&.at(1) == base

      merge = pairs.find { |row| row.size != 2 }
      raise Error, "verification requires a single parent for #{merge.first}" if merge

      pairs
    end
  end
end
