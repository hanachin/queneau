# frozen_string_literal: true

require_relative 'declared_history'

module CopAudit
  # Measure overlap in the histories that declared_history.rb checked.
  # All pairs use one compilation mode, even when different CLI checks
  # were selected. This report cannot authorize an edit.
  class HistoryBodies
    LEAN = File.expand_path('../flow_check', __dir__)
    SCRIPT = File.expand_path('history_bodies.lean', __dir__)

    def initialize(dir)
      @history = DeclaredSteps.new(dir)
      @parents = @history.checked.last
      @report = JSON.parse(File.read(File.join(dir, 'endpoints.json')), symbolize_names: true)
      raise 'wrong history' unless @report.fetch_values(:base, :tip) == [@history.start, @history.tip]
    end

    def run
      Dir.mktmpdir('history-bodies-') do |dir|
        @dir = dir
        @pairs = []
        @inputs = 0
        files = @report.fetch(:prefixes).map { |path, versions| prepare(path, versions) }
        return [] if files.empty?

        records = inspect_pairs
        files.map { |file| summarize(file, records) }
      end
    end

    private

    def image(path, commit, digest)
      source = @history.repo.git('cat-file', 'blob', "#{commit}:#{path}")
      raise 'wrong version' unless Digest::SHA256.hexdigest(source) == digest

      ibf = Queneau::Lean::Binary.compile(source, path.to_s, specialized_instruction: false)
      @inputs += 1
      name = "#{@inputs}.#{ibf.stamp}"
      File.binwrite(File.join(@dir, name), ibf.bytes)
      name
    end

    def pair(left, right)
      @pairs << "#{left} #{right}"
      @pairs.size - 1
    end

    def versions_for(path, versions)
      rows = @parents.each_with_index.select { |step, _| step.fetch(:explanation).key?(path) }
      raise 'incomplete path history' unless rows.length == versions.length

      rows.zip(versions).each do |(step, index), row|
        digest = row.fetch(:after)
        proof = step.fetch(:explanation).fetch(path).fetch(0)
        raise 'different step' unless row.fetch(:step) == index + 1 && proof.fetch(:after) == digest

        yield image(path, step.fetch(:commit), digest), kind(proof), row.fetch(:status)
      end
    end

    def prepare(path, versions)
      ends = @report.fetch(:explanation).fetch(path).fetch(0)
      first = previous = image(path, @history.start, ends.fetch(:before))
      groups = { iseq: [], internal: [], declared: [] }
      edge = nil
      versions_for(path, versions) do |current, group, status|
        index = pair(previous, current)
        groups.fetch(group) << index
        edge ||= [pair(first, previous), index, pair(first, current)] if status == 'held'
        previous = current
      end
      { path: path, groups: groups, edge: edge, direct: pair(first, previous) }
    end

    def kind(proof)
      return :declared if proof.dig(:proof, :assume)&.any?
      return :iseq if proof.fetch(:matched_by) == 'prism_iseq'
      return :internal if %w[prism_flow prism_guards].include?(proof.fetch(:matched_by))

      raise 'unknown proof'
    end

    def inspect_pairs
      File.write(File.join(@dir, 'pairs'), @pairs.join("\n"))
      out, err, status = Open3.capture3('lake', 'env', 'lean', '--run', SCRIPT, @dir,
                                        *@history.settings.fetch(:assume), chdir: LEAN)
      raise "IBF inspection failed: #{err} #{out.lines.last}" unless status.success?

      records = out.lines.map { |line| JSON.parse(line).to_h }
      raise 'missing comparison' unless records.size == @pairs.size

      records
    end

    def group_ids(file, records)
      file.fetch(:groups).transform_values { |indices| records.values_at(*indices).flat_map(&:keys).uniq.sort }
    end

    def summarize(file, records)
      earlier, added, both = records.values_at(*file.fetch(:edge))
      groups = group_ids(file, records)
      final = records.fetch(file.fetch(:direct))
      { path: file.fetch(:path), earlier: earlier, added: added, shared: earlier.keys & added.keys,
        same_union: (earlier.keys | added.keys).sort == both.keys.sort, groups: groups,
        shared_over_history: groups[:internal] & groups[:declared], final: final,
        same_final_union: groups.values.flatten.uniq.sort == final.keys.sort }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby history_bodies.rb HISTORIES...' if ARGV.empty?
  ARGV.each { |dir| CopAudit::HistoryBodies.new(dir).run.each { |row| puts JSON.generate(row) } }
end
