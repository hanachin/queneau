# frozen_string_literal: true

require 'json'
require 'stringio'
require_relative '../../lib/queneau'

module CopAudit
  # A CLI refusal names the first held file. In the fixture repository,
  # build one temporary commit for all matched paths and one for each
  # held path. Only the two original Git snapshots supply file contents.
  class VerifyGroups
    def initialize(dir, checker)
      @repo = Queneau::Repository.new(File.realpath(File.join(dir, 'cop/work')))
      first = JSON.parse(File.open(File.join(dir, 'cop/create.jsonl'), &:readline))
      summary = JSON.parse(File.read(File.join(dir, 'endpoints.json')))
      @base, @tip, @proofs = summary.fetch_values('base', 'tip', 'explanation')
      raise 'different history' unless @repo.resolve('HEAD') == @tip && first.fetch('base') == @base
      raise 'different files' unless changed(@tip) == @proofs.keys.sort

      @all = first.fetch('assume')
      @flags = ["--lean=#{File.realpath(checker)}", '--sources=iseq,flow,guards', '-j1', '--explain']
    end

    def run
      passed, held = @proofs.keys.partition { |path| @proofs.fetch(path).first.fetch('status') == 'matched' }
      groups = held.map { |path| [path] }
      groups.unshift(passed) unless passed.empty?
      groups.map { |paths| check(paths, paths == passed) }
    end

    # Compare the same two blobs twice without one term. The original
    # policy may supply an alternative that the displayed proof did not use.
    def withhold(&)
      return enum_for(__method__) unless block_given?

      @proofs.each do |path, steps|
        used = declarations(steps)
        next if used.empty?

        results = fixture([path]) do |target, _|
          replay = verify('all', target, used, true)
          raise 'different replay' unless replay == @proofs.slice(path)

          used.map { |term| trial(path, target, used, term) }
        end
        results.each(&)
      end
    end

    private

    def declarations(steps)
      raise 'expected one endpoint comparison' unless steps.one?

      proof = steps.first.fetch('proof')
      raise 'incomplete explanation' if proof.fetch('kind') == 'unavailable'

      used = proof.fetch('assume', [])
      raise 'unexpected terms' unless (used - @all).empty?

      used
    end

    def changed(tip)
      @repo.git('diff', '--no-renames', '--name-only', '-z', @base, tip, '--').split("\0").sort
    end

    def fixture(paths)
      @repo.isolated(@base) do |work|
        work.git('restore', '--source', @tip, '--staged', '--', *paths)
        tree = work.git('write-tree').chomp
        target = work.git('commit-tree', tree, '-p', @base, '-m', 'Verification fixture').chomp
        raise 'different selection' unless changed(target) == paths.sort

        yield target, tree
      end
    end

    def check(paths, expected)
      fixture(paths) do |target, tree|
        %w[all cop].each do |mode|
          result = verify(mode, target, @all, expected)
          raise 'different proofs' unless result == @proofs.slice(*paths)
        end
        { tree: tree, paths: paths, verified: expected }
      end
    end

    def without(terms, term)
      dependencies = Queneau::Lean::Assumptions::REQUIRES
      terms.reject { |entry| entry == term || dependencies[entry.partition(':').first] == term }
    end

    def trial(path, target, used, term)
      selected = without(used, term)
      reduced = endpoint(path, target, selected)
      alternate = endpoint(path, target, without(@all, term))
      { path: path, drop: term, removed: used - selected, reduced: reduced.fetch('status'),
        alternate: alternate.fetch('status'), other: alternate.dig('proof', 'assume') }
    end

    def endpoint(path, target, terms)
      steps = verify('all', target, terms).fetch(path)
      expected = @proofs.fetch(path).first.fetch_values('before', 'after')
      raise 'different inputs' unless steps.one? && steps.first.fetch_values('before', 'after') == expected
      raise 'invalid proof' if steps.first.dig('proof', 'kind') == 'unavailable'

      steps.first
    end

    def verify(mode, target, terms, expected = nil)
      flags = @flags.dup
      flags << "--assume=#{terms.join(',')}" unless terms.empty?
      out = StringIO.new
      err = StringIO.new
      code = Queneau::CLI.run([*flags, "--verify=#{mode}", "#{@base}..#{target}"], out: out, err: err)
      unless [0, 2].include?(code) && (expected.nil? || expected == code.zero?)
        raise "unexpected exit #{code}: #{err.string}"
      end

      checked(JSON.parse((code.zero? ? out : err).string.lines.first), mode, target, code.zero?)
    end

    def checked(result, mode, target, matched)
      event = matched ? 'verified' : 'verification_failed'
      raise 'different interval' unless result.fetch_values('event', 'mode', 'base', 'commit') ==
                                        [event, mode, @base, target]

      steps = result.fetch('explanation')
      status = matched ? 'matched' : 'held'
      raise 'inconsistent result' unless steps.values.all? { |list| list.one? && list.first.fetch('status') == status }

      steps
    end
  end
end

if $PROGRAM_NAME == __FILE__
  withhold = ARGV.delete('--withhold')
  abort 'Usage: ruby verify_groups.rb [--withhold] HISTORIES CHECKER' unless ARGV.size == 2
  audit = CopAudit::VerifyGroups.new(*ARGV)
  rows = withhold ? audit.withhold : audit.run
  rows.each { |row| puts JSON.generate(row) }
end
