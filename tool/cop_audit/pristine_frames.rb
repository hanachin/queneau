# frozen_string_literal: true

require_relative 'pristine'

module CopAudit
  # Select one original correction at a time, including the tool outside
  # the 35 library files. Both directions must identify the same edit.
  class PristineFrames
    ASSIGN = 'Style/ParallelAssignment'
    RETURN = 'Style/RedundantReturn'
    TOOL = 'tool/test-coverage.rb'
    SHA = 'a3602905eaf16a558a9d27129fa89dd65601b88d737149b38f523885418ea05d'
    CASES = [[TOOL, ASSIGN, 91, 'getlocal_WC_0'], ['lib/pp.rb', ASSIGN, 487, 'putnil'],
             ['lib/optparse.rb', ASSIGN, 1767, 'getlocal_WC_1'],
             ['lib/delegate.rb', RETURN, 464, nil], ['lib/ipaddr.rb', RETURN, 109, nil]].freeze

    def initialize(project)
      @project = project
      @files = @project.files.merge(TOOL => File.read(File.join(@project.mri, TOOL)))
      raise 'wrong tool source' unless Digest::SHA256.hexdigest(@files.fetch(TOOL)) == SHA
    end

    def run
      @project.worktree do
        Dir.mkdir('tool')
        File.write(TOOL, @files.fetch(TOOL))
        @project.comparisons do |compare|
          CASES.each { |entry| check(compare, *entry) }
          combined(compare)
        end
      end
    end

    private

    def correction(path, cop, line, source = @files.fetch(path))
      rows = InitialOffenses.new(only: [cop]).enum_for(:each_source, path, source)
      hits = rows.select { |row| row.fetch(:location).first == line }
      raise "expected one safe correction at #{path}:#{line}" unless hits.one? && hits.first.fetch(:safe)

      hits.first
    end

    def internal(step)
      raise "unexpected comparison #{step}" unless step.fetch(:matched_by) == 'prism_guards'

      info = step.fetch(:proof)
      raise 'changed premise' unless info.fetch(:kind) == 'internal' && !info.key?(:assume)

      info.fetch(:paths).map { |path| path.transform_keys(&:to_sym) }
    end

    def proof(step, producer)
      paths = internal(step)
      expected = producer ? 'local-write' : 'unreachable-tail'
      raise 'wrong instruction range' unless paths.one? && paths.first.fetch(:change) == expected
      raise 'wrong producer' unless paths.first[:producer] == producer

      check_parent(paths.first) if producer == 'getlocal_WC_1'

      paths.first
    end

    def check_parent(path)
      raise 'wrong lexical owner' unless path.values_at(:record, :parent, :readSlot, :slot) == [156, 59, 0, 0]

      store = path.fetch(:nextWrite)
      raise 'wrong parent store' unless store.fetch_values('record', 'slot') == [59, 1]
      raise 'wrong store PCs' unless store.fetch_values('pcBefore', 'pcAfter').sort == [196, 197]
    end

    def check(compare, path, cop, line, producer)
      row = correction(path, cop, line)
      pair = row.fetch(:versions)
      first, last = [pair, pair.reverse].map { |versions| proof(compare.call(path, *versions).fetch(:lean), producer) }
      forward = first.values_at(:record, :beforeOps, :afterOps)
      raise 'different instructions in reverse' unless forward == last.values_at(:record, :afterOps, :beforeOps)

      hashes = pair.map { |s| Digest::SHA256.hexdigest(s) }
      puts JSON.generate(row.except(:versions).merge(paths: [first], hashes: hashes))
    end

    def versions(path)
      revisions = [@files.fetch(path)]
      [['Style/GuardClause', 1242], [RETURN, 1245], [RETURN, 116]].each do |cop, line|
        revisions << correction(path, cop, line, revisions.last).fetch(:versions).last
      end
      revisions
    end

    def positions(paths, reverse)
      keys = reverse ? %i[record pcAfter pcBefore] : %i[record pcBefore pcAfter]
      paths.map { |entry| entry.fetch_values(*keys) }
    end

    # In single? the right-hand putnil is the destination of the earlier
    # branch. Another edited method makes the whole image require guards.
    def combined(compare)
      path = 'lib/resolv.rb'
      revisions = versions(path)
      steps = revisions.each_cons(2).map { |pair| compare.call(path, *pair).fetch(:lean).fetch(:matched_by) }
      raise 'different steps' unless steps == %w[prism_flow prism_flow prism_guards]

      paths, reverse = endpoints(compare, path, revisions.first, revisions.last)
      expected = [[10, 13, 13], [152, 20, 20], [152, 24, 22]]
      raise 'lost a branch' unless positions(paths, false) == expected && positions(reverse, true) == expected

      hashes = revisions.map { |version| Digest::SHA256.hexdigest(version) }
      puts JSON.generate(id: 'resolv-combined', path: path, steps: steps, paths: paths, hashes: hashes)
    end

    def endpoints(compare, path, left, right)
      [[left, right], [right, left]].map { |pair| internal(compare.call(path, *pair).fetch(:lean)) }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby pristine_frames.rb MRI_SOURCE CHECKER' unless ARGV.size == 2
  $VERBOSE = nil
  CopAudit::PristineFrames.new(CopAudit::Pristine.new(*ARGV)).run
end
