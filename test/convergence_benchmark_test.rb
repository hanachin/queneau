# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/benchmark_convergence'

class ConvergenceBenchmarkTest < Minitest::Test
  def test_every_registered_autocorrector_is_explicitly_enabled
    config = YAML.safe_load(CopAudit::ConvergenceBenchmark.all_config)
    settings = config.delete('AllCops')
    assert settings['DisabledByDefault']
    assert_equal RuboCop::Cop::Registry.all.select(&:support_autocorrect?).map(&:cop_name).sort, config.keys.sort
    assert(config.values.all? { |options| options['Enabled'] })
    refute_empty config.fetch('Style/Copyright').fetch('AutocorrectNotice')
  end

  def test_runs_a_full_pass_on_a_copy_and_leaves_the_original_untouched
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, 'lib'))
      path = File.join(dir, 'lib/sample.rb')
      original = "puts 'ok'  \n"
      File.write(path, original)
      out = File.join(dir, 'out')
      # Other CLI tests register temporary cops in the test process.
      script = File.expand_path('../tool/cop_audit/benchmark_convergence.rb', __dir__)
      args = [dir, out, 'all', 'ast,iseq', 'prism,parse.y']
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, script, *args)
      assert status.success?, stderr
      result = JSON.parse(stdout, symbolize_names: true)
      assert_equal original, File.read(path)
      assert_equal "puts 'ok'\n", File.read(File.join(out, 'work/lib/sample.rb'))
      assert_equal 1, result[:changed]
      assert_operator result[:passes], :>=, 2
      assert_operator result[:attempts], :>=, 1
      assert_operator result[:seconds], :>, 0
      assert_raises(Errno::EEXIST) { CopAudit::ConvergenceBenchmark.new(*args).run }
    end
  end
end
