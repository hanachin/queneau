# frozen_string_literal: true

require_relative 'pristine'

module CopAudit
  # Run only with trusted distribution sources and the corrections generated
  # in this audit. Do not load the project's Bundler setup in the test VM.
  class DistributionTests
    OPT = 'lib/optparse.rb'
    PP = 'lib/pp.rb'
    ENVIRONMENT = { 'RUBYOPT' => nil, 'RUBYLIB' => nil }.freeze
    OPT_PROBE = <<~'RUBY'
      require 'optparse'
      raise 'wrong optparse.rb' unless $LOADED_FEATURES.include?(File.realpath('optparse.rb'))
      puts 'preload complete'
      class Token; end
      %w[--foo=VAL --no-foo=VAL].each do |switch|
        parser = OptionParser.new
        parser.accept(Token, /.+/)
        parser.on(switch, Token) {}
        puts 'registered'
      rescue ArgumentError => e
        puts "#{e.class}: #{e.message}"
      end
    RUBY
    COMPLETION = <<~RUBY
      require 'optparse'
      raise 'wrong optparse.rb' unless $LOADED_FEATURES.include?(File.realpath('optparse.rb'))
      repeated = {}.compare_by_identity
      3.times { |i| repeated['abc'.dup] = i }
      [{abc: :symbol, 'abc' => :string}, {'abc' => :string, abc: :symbol},
       {'abc' => :string, abd: :symbol}, {abc: :first, 'abc' => :first}, repeated].each do |map|
        p catch(:ambiguous) { map.extend(OptionParser::Completion).complete('ab') }
      end
    RUBY
    COUNTS = /(\d+) tests, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips/

    def initialize(project)
      @mri = project.mri
    end

    def registration(text)
      with_lib(OPT => text) do
        out, status = launch('-e', OPT_PROBE)
        next summary(out, status) unless status.success?
        raise "registration failed: #{out}" unless out.lines.size == 3 && out.lines.first.chomp == 'preload complete'

        out.lines.drop(1).map(&:chomp)
      end
    end

    def pp_tests(text, only: false)
      args = only ? %w[--name test_basic_object test_pp.rb] : %w[test_pp.rb]
      with_lib(PP => text) { test(%w[pp], args) }
    end

    def completion(text)
      with_lib(OPT => text) do
        out, status = launch('-e', COMPLETION)
        raise "completion failed: #{out}" unless status.success?

        out.lines(chomp: true)
      end
    end

    def suite(files)
      subset = Pristine::LIBS.to_h { |name| ["lib/#{name}.rb", files.fetch("lib/#{name}.rb")] }
      with_lib(subset) { test(Pristine::LIBS, %w[test_ipaddr.rb test_prettyprint.rb test_pp.rb optparse]) }
    end

    # A load error in the first library may hide independent failures.
    # Check each file against the installed versions of the other libraries.
    def separate(files)
      Pristine::LIBS.to_h do |name|
        path = "lib/#{name}.rb"
        args = name == 'optparse' ? ['optparse'] : ["test_#{name}.rb"]
        [name, with_lib(path => files.fetch(path)) { test([name], args) }]
      end
    end

    private

    def with_lib(files)
      Dir.mktmpdir('queneau-suite-') do |dir|
        Dir.chdir(dir) do
          files.each { |path, text| File.write(File.basename(path), text) }
          FileUtils.cp_r(File.join(@mri, 'lib/optparse'), '.') if files.key?(OPT)
          yield
        end
      end
    end

    def launch(*)
      Open3.capture2e(ENVIRONMENT, RbConfig.ruby, '--disable-gems', '-I', Dir.pwd, *)
    end

    def test(libs, args)
      checks = libs.map do |name|
        "require '#{name}'; raise 'wrong #{name}' unless $LOADED_FEATURES.include?(File.realpath('#{name}.rb'))"
      end
      File.write('preload.rb', (checks + ["puts 'preload complete'"]).join("\n"))
      out, status = launch('-r./preload', File.join(@mri, 'test/runner.rb'), '--color=never', '--tty=no',
                           '--ruby', RbConfig.ruby, '--seed', '12345', *args)
      summary(out, status)
    end

    def stage(out, counts)
      return 'load' unless out.lines.any? { |line| line.chomp == 'preload complete' }

      counts ? 'tests' : 'runner'
    end

    def summary(out, status)
      raise "test VM killed: #{status}" unless status.exited?

      out = out.gsub(Dir.pwd, '.')
      counts = out.match(COUNTS)
      details = counts ? out.lines.grep(/\A[^\s].*#test_|^\w+Error: /).map(&:chomp) : out.lines.first(3).map(&:chomp)
      { stage: stage(out, counts), status: status.exitstatus, details: details,
        counts: counts && %i[tests assertions failures errors skips].zip(counts.captures.map(&:to_i)).to_h }
    end
  end
end
