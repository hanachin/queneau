# frozen_string_literal: true

require_relative 'pristine'
require_relative 'file_survey'

module CopAudit
  # Execute only the four pinned files and RuboCop's corrections to them.
  # The normal audit never executes the programs whose IBFs it compares.
  class FrameExamples
    PARALLEL = 'Style/ParallelAssignment'
    CASES = {
      'ast-2.4.3/lib/ast/node.rb' => [
        'f5af4b71ca8c7436e521ac8274e0b66abe95eba8917715cbad40c7f88053cab8', PARALLEL, 73, <<~RUBY
          node = AST::Node.allocate
          children = Object.new
          children.define_singleton_method(:to_a) { [node.type] }
          node.send(:initialize, :call, children)
          p [node.type, node.children]
        RUBY
      ],
      'benchmark-0.5.0/lib/benchmark.rb' => [
        '870c1070a6cd475dc849f5ea584f93aa98bfcbbd0b5368eb5e27f7c82349619b', PARALLEL, 457, <<~RUBY
          times = Benchmark::Tms.allocate
          label = Object.new
          label.define_singleton_method(:to_s) { times.real.inspect }
          times.send(:initialize, 1, 2, 3, 4, 5, label)
          p [times.real, times.label]
        RUBY
      ],
      'power_assert-3.1.0/lib/power_assert/parser.rb' => [
        'c683781fc004704aadd29c2643feb5f099bd1d561d51d7c0d31684f17ca2826c', PARALLEL, 37, <<~RUBY
          parser = PowerAssert.const_get(:Parser).allocate
          [true, false, nil].each do |verbose|
            $VERBOSE = verbose
            ['1', 'if'].each do |text|
              p [parser.send(:valid_syntax?, text), $VERBOSE]
            end
          end
        RUBY
      ],
      'resolv-replace-0.2.0/lib/resolv-replace.rb' => [
        '1e4c69287e4784a33992c0de175e9d11e5d04657685e3b9f343d695e68f0f36d', 'Style/RedundantReturn', 12, <<~RUBY
          def Resolv.getaddress(host) = host
          fired = false
          trace = TracePoint.new(:return) do |event|
            next unless event.self.equal?(IPSocket) && event.method_id == :getaddress && !fired
            fired = true
            raise Resolv::ResolvError
          end
          p IPSocket.getaddress('127.0.0.1')
          begin
            trace.enable { IPSocket.getaddress('127.0.0.1') }
          rescue SocketError, Resolv::ResolvError => e
            p e.class
          end
          raise 'no return event' unless fired
        RUBY
      ]
    }.freeze

    def initialize(checker, gems)
      @checker = File.realpath(checker)
      @gems = File.realpath(gems)
      raise 'expected RuboCop 1.93.0' unless RuboCop::Version::STRING == '1.93.0'
    end

    def run
      Dir.mktmpdir do |dir|
        Dir.chdir(dir) do
          RuboCop::PathUtil.reset_pwd
          File.write('.rubocop.yml', FileSurvey::CONFIG)
          CASES.each { |path, args| puts JSON.generate(example(path, *args)) }
        end
      end
    end

    private

    def example(path, digest, cop, line, probe)
      source = File.read(File.join(@gems, path))
      raise "different source for #{path}" unless Digest::SHA256.hexdigest(source) == digest

      File.write('example.rb', source)
      before = observe(probe)
      changed = correct(cop, line)
      after = observe(probe)
      verdicts = [[], ["--lean=#{@checker}", Pristine::LEAN]].map do |args|
        select(source, cop, *args)
      end
      isolate(source, cop, line, probe, after)
      raise 'a difference was accepted' if before != after && verdicts.uniq != ['original']

      { path: path, cop: cop, line: line, corrected: changed, original: before, result: after,
        default: verdicts.first, lean: verdicts.last }
    end

    def isolate(source, cop, line, probe, expected)
      fixes = InitialOffenses.new(only: [cop]).enum_for(:each_source, 'example.rb', source)
      matches = fixes.select { |row| row.fetch(:location).first == line }
      raise 'ambiguous correction' unless matches.one? && matches.first.fetch(:safe)

      File.write('example.rb', matches.first.fetch(:versions).last)
      raise 'different result for one correction' unless observe(probe) == expected
    end

    def observe(probe)
      env = { 'RUBYOPT' => nil, 'RUBYLIB' => nil }
      text, error, status = Open3.capture3(env, RbConfig.ruby, '--disable-gems', '-r./example', '-e', probe)
      raise error unless status.success?

      text.lines(chomp: true)
    end

    def correct(cop, line)
      out, error, status = Open3.capture3(RbConfig.ruby, Gem.bin_path('rubocop', 'rubocop'), '-a',
                                          '--only', cop, '--cache', 'false', '--no-server', '--no-parallel',
                                          '--format', 'json', 'example.rb')
      raise error unless [0, 1].include?(status.exitstatus)

      edits = JSON.parse(out).fetch('files').first.fetch('offenses').select { |o| o.fetch('corrected') }
      raise 'unexpected correction' unless edits.all? { |o| o.fetch('cop_name') == cop && o.dig('correction', 'safe') }

      lines = edits.map { |o| o.fetch('location').fetch('start_line') }
      raise 'missing correction' unless lines.include?(line)

      lines
    end

    def select(source, cop, *)
      out, error, status = Open3.capture3(RbConfig.ruby, Pristine::CLI, *, '--only', cop, '--stdin', 'example.rb',
                                          stdin_data: source)
      raise error unless status.success?
      return 'original' if out == source
      return 'corrected' if out == File.read('example.rb')

      'partial'
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby frame_examples.rb CHECKER GEMS_DIRECTORY' unless ARGV.size == 2
  CopAudit::FrameExamples.new(*ARGV).run
end
