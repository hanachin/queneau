# frozen_string_literal: true

require 'json'
require 'stringio'
require_relative '../../lib/queneau'

module CopAudit
  # Re-run the actual CLI for every pair of commits in a check_pristine
  # fixture. Use the original policy for each comparison. Parent reports
  # are controls, never evidence supplied to --verify=all.
  class VerifyIntervals
    def initialize(dir, checker)
      @path = File.realpath(File.join(dir, 'cop/work'))
      @parents = File.foreach(File.join(dir, 'cop/verify.jsonl')).map { |line| JSON.parse(line) }.reverse
      @commits = history
      @flags = ["--lean=#{File.realpath(checker)}", '--sources=iseq,flow,guards', '-j1', '--explain']
      terms = @parents.first.fetch('assume', [])
      @flags << "--assume=#{terms.join(',')}" unless terms.empty?
    end

    def run
      Dir.chdir(@path) do
        @commits.each_index.to_a.combination(2) do |first, last|
          result = verify(@commits.fetch(first), @commits.fetch(last))
          if last == first + 1 && result != @parents.fetch(first).merge('mode' => 'all')
            raise "different parent result at #{last}"
          end

          yield result.merge(first: first, last: last)
        end
      end
    end

    private

    def history
      repo = Queneau::Repository.new(@path)
      commits = repo.git('rev-list', '--reverse', '--parents', 'HEAD').lines.map(&:split)
      expected = commits.each_cons(2).map do |left, right|
        raise 'nonlinear history' unless right.drop(1) == [left.first]

        [left.first, right.first]
      end
      actual = @parents.map { |row| row.fetch_values('base', 'commit') }
      raise 'different parent history' if expected.empty? || expected != actual

      commits.map(&:first)
    end

    def verify(base, tip)
      out = StringIO.new
      err = StringIO.new
      code = Queneau::CLI.run([*@flags, '--verify=all', "#{base}..#{tip}"], out: out, err: err)
      raise "unexpected exit #{code}: #{err.string}" unless [0, 2].include?(code)

      row = JSON.parse((code.zero? ? out : err).string.lines.fetch(0))
      event = code.zero? ? 'verified' : 'verification_failed'
      raise 'different interval' unless row.fetch_values('event', 'mode', 'base', 'commit') == [event, 'all', base, tip]

      row
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby verify_intervals.rb HISTORIES CHECKER' unless ARGV.size == 2

  $stdout.sync = true
  CopAudit::VerifyIntervals.new(*ARGV).run { |row| puts JSON.generate(row) }
end
