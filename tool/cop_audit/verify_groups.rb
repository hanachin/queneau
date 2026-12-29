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

      @flags = ["--lean=#{File.realpath(checker)}", '--sources=iseq,flow,guards',
                "--assume=#{first.fetch('assume').join(',')}", '-j1', '--explain']
    end

    def run
      passed, held = @proofs.keys.partition { |path| @proofs.fetch(path).first.fetch('status') == 'matched' }
      groups = held.map { |path| [path] }
      groups.unshift(passed) unless passed.empty?
      groups.map { |paths| check(paths, paths == passed) }
    end

    private

    def changed(tip)
      @repo.git('diff', '--no-renames', '--name-only', '-z', @base, tip, '--').split("\0").sort
    end

    def check(paths, expected)
      @repo.isolated(@base) do |work|
        work.git('restore', '--source', @tip, '--staged', '--', *paths)
        tree = work.git('write-tree').chomp
        target = work.git('commit-tree', tree, '-p', @base, '-m', 'Verification fixture').chomp
        raise 'different selection' unless changed(target) == paths.sort

        %w[all cop].each { |mode| verify(mode, target, paths, expected) }
        { tree: tree, paths: paths, verified: expected }
      end
    end

    def verify(mode, target, paths, expected)
      out = StringIO.new
      err = StringIO.new
      code = Queneau::CLI.run([*@flags, "--verify=#{mode}", "#{@base}..#{target}"], out: out, err: err)
      raise "unexpected exit #{code}: #{err.string}" unless code == (expected ? 0 : 2)

      result = JSON.parse((expected ? out : err).string.lines.first)
      event = expected ? 'verified' : 'verification_failed'
      raise 'different interval' unless result.fetch_values('event', 'mode', 'base', 'commit') ==
                                        [event, mode, @base, target]
      raise 'different proofs' unless result.fetch('explanation') == @proofs.slice(*paths)
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby verify_groups.rb HISTORIES CHECKER' unless ARGV.size == 2
  CopAudit::VerifyGroups.new(*ARGV).run.each { |row| puts JSON.generate(row) }
end
