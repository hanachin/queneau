# frozen_string_literal: true

require 'minitest/autorun'
require 'stringio'
require 'queneau'

module WorkerChecks
  # MRI's global Ractor.count can lag behind join during native thread teardown.
  def active_workers
    ObjectSpace.each_object(Ractor).select { |r| r.name == 'queneau-verifier' && r.alive? }
  end
end

class RepoTest < Minitest::Test
  CONFIG = <<~YAML
    AllCops:
      TargetRubyVersion: 4.1
      NewCops: disable
  YAML

  def project(files, config: CONFIG)
    Dir.mktmpdir('fixture-') do |dir|
      Dir.chdir(dir) do
        git('init', '-q', '-b', 'main')
        git('config', 'user.name', 'Fixture')
        git('config', 'user.email', 'fixture@example.invalid')
        git('config', 'commit.gpgsign', 'false')
        git('config', 'core.hooksPath', '.git/local-hooks')
        File.write('.rubocop.yml', config)
        files.each do |path, text|
          FileUtils.mkdir_p(File.dirname(path))
          File.binwrite(path, text)
        end
        git('add', '.')
        git('commit', '-qm', 'fixture')
        yield
      end
    end
  end

  def git(*)
    out, err, status = Open3.capture3('git', *)
    raise err unless status.success?

    out.chomp
  end

  def cli(*args, exit_code: 0)
    out = StringIO.new
    err = StringIO.new
    result = Queneau::CLI.run(args, out: out, err: err)
    assert_equal exit_code, result, err.string
    return err.string unless result.zero?
    return out.string if args.include?('--diff')

    out.string.lines.map { |line| JSON.parse(line, symbolize_names: true) }
  end
end
