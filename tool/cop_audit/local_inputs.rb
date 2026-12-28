# frozen_string_literal: true

# Run only the pinned standard library snapshots in short-lived children.
require 'digest'
require 'json'
require 'open3'
require 'tmpdir'

module CopAudit
  # The truth of a local is a different question from whether an
  # application can observe a new send on nil.
  class LocalInputs
    OPTPARSE = <<~'RUBY'
      class Options < Array
        attr_accessor :value

        def each(&work)
          super
          work.binding.local_variable_set(:not_style, value)
        end
      end
      [nil, false].each do |value|
        opts = Options['--flag']
        opts.value = value
        begin
          p OptionParser.new.make_switch(opts)[3]
        rescue NoMethodError => e
          puts "#{e.receiver.inspect}.#{e.name}"
        end
      end
    RUBY
    TIME = <<~'RUBY'
      def sample(now)
        calls = 0
        trace = TracePoint.new(:c_call) do |event|
          calls += 1 if event.method_id == :respond_to? && event.self.equal?(now) && event.path == ARGV[0]
        end
        result = trace.enable { Time.parse('2001-01-01', now) }
        puts "#{result.year}/#{calls}"
      rescue RuntimeError => e
        puts e.message
      end
      sample(nil)
      sample(false)
      class FalseClass
        def getlocal = raise('false.getlocal')
      end
      class NilClass
        def getlocal = raise('nil.getlocal')
      end
      sample(nil)
      sample(false)
    RUBY
    # Start after rubocop -a, stop after Style/SafeNavigation, and
    # include Lint/RedundantSafeNavigation in the final tree.
    VERSIONS = {
      'optparse' => [OPTPARSE, %w[
        9a0b41f914e6486922cc77f315a6d771e9f3cc505fa8953ee44035a1cf28c67c
        f0abdefa3d8272c18633e048898de63779fba20a51f210052fe43d9b2bf65de3
        2fef362423ef981ef586db11258250126b016a8d7dc34505e243444081ccd531
      ]],
      'time' => [TIME, %w[
        dce9d5d2b8df5bbf6c81f1f63e2ce4a5400df0044a591deb57cf9e04a26e3a3b
        34be94574d4bbfea705d4c998e02cd888ad059753dda952a43e199aa6718151b
        060f509c09c83deeb0d702ca3c7408af969bfed54ffc5effc4c5592fdc2ddb5c
      ]]
    }.freeze

    EXPECTED = {
      'optparse' => [%w[nil nil], %w[nil false.new], %w[nil false.new]],
      'time' => [%w[2001/0 2001/0 2001/0 2001/0], %w[2001/0 2001/1 2001/0 false.getlocal],
                 %w[2001/1 2001/1 nil.getlocal false.getlocal]]
    }.freeze

    def initialize(repo)
      @repo = File.expand_path(repo)
    end

    def run
      revisions = [git('rev-list', '--max-parents=0', 'HEAD'),
                   git('log', '-1', '--format=%H', '--grep=^Fix Style/SafeNavigation$'), 'HEAD']
      Dir.mktmpdir do |dir|
        VERSIONS.to_h do |name, (probe, hashes)|
          results = revisions.zip(hashes).map do |rev, sha|
            text = git('show', "#{rev}:lib/#{name}.rb", strip: false)
            raise "unexpected #{name} fixture" unless Digest::SHA256.hexdigest(text) == sha

            observe(File.join(dir, "#{name}.rb"), text, probe)
          end
          [name, results]
        end
      end
    end

    private

    def git(*, strip: true)
      result = execute('git', '-C', @repo, *)
      strip ? result.strip : result
    end

    def observe(file, text, code)
      File.binwrite(file, text)
      result = execute({ 'RUBYOPT' => nil, 'RUBYLIB' => nil, 'TZ' => 'UTC' },
                       RbConfig.ruby, '--disable-gems', '-r', file, '-e', code, file)
      result.lines(chomp: true)
    end

    def execute(*)
      out, err, status = Open3.capture3(*)
      raise err unless status.success?

      out
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby local_inputs.rb HISTORY_DIR/details-cop' unless ARGV.one?
  actual = CopAudit::LocalInputs.new(ARGV.first).run
  puts JSON.generate(actual)
  abort 'observations changed' unless actual == CopAudit::LocalInputs::EXPECTED
end
