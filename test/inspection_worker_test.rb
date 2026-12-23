# frozen_string_literal: true

require_relative 'test_helper'

class InspectionWorkerTest < RepoTest
  def test_default_job_count_and_explicit_workers
    Dir.mktmpdir do |dir|
      log = File.join(dir, 'calls')
      plugin = <<~RUBY
        module RuboCop
          module Cop
            module Example
              class TrackWorkers < Base
                extend AutoCorrector
                def on_str(node)
                  return unless node.source == '"x"'
                  add_offense(node, message: 'Use single quotes') do |corrector|
                    File.open(#{log.inspect}, 'a') { |f| f.puts Process.pid }
                    corrector.replace(node, "'x'")
                  end
                end
              end
            end
          end
        end
      RUBY
      config = "#{CONFIG}require: ./cop.rb\nExample/TrackWorkers:\n  Enabled: true\n"
      project({ 'cop.rb' => plugin, 'a.rb' => 'p "x"', 'b.rb' => 'p "x"' }, config: config) do
        cli('--preview', '--only', 'Example/TrackWorkers', 'a.rb', 'b.rb')
        assert_equal [Etc.nprocessors, 2].min, File.readlines(log).uniq.size
        File.truncate(log, 0)

        rows = cli('-j2', '--only', 'Example/TrackWorkers', '--commit', '--branch', 'workers')
        assert_equal 2, rows.find { |row| row[:event] == 'step' }[:files]
        calls = File.readlines(log).map(&:to_i).tally
        assert_equal [2, 2], calls.values.sort
        refute_includes calls, Process.pid
        calls.each_key { |pid| assert_raises(Errno::ECHILD) { Process.wait(pid, Process::WNOHANG) } }
      end
    end
  end

  def test_lost_worker_aborts_the_run
    inspector = Object.new
    def inspector.discover(*)
      exit! 1
    end
    error = assert_raises(Queneau::Error) do
      Queneau::InspectionWorker.open(inspector, 2) do |workers|
        Queneau::VerificationPool.open(2) do |pool|
          pool.map(%w[a b]) { |path, _, index| workers[index].discover(path, 'p 1') }
        end
      end
    end
    assert_includes error.message, 'worker stopped'
  end
end
