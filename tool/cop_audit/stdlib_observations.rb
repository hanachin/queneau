# frozen_string_literal: true

require_relative 'held_scenarios'

module CopAudit
  # Run only in the trusted MRI sample after -a and default Queneau.
  # The two processes load separate copies of the standard library file.
  class StdlibObservations
    PROBES = {
      1 => 'Timeout::Error.handle_timeout("x") { |ex| begin; raise ex; rescue; :caught; end }',
      2 => 'io = Object.new; def io.read(*) = raise(StopIteration); FileUtils.compare_stream(io, io)',
      4 => 'v = Object.new; def v.year = 2021; def v.mon = raise(StopIteration); ' \
           'Time.parse("12:00", v).strftime("%F %H:%M")',
      16 => 'Time.httpdate(nil)',
      27 => 'OpenURI.check_options([[:encoding, "UTF-8"]])',
      29 => 'Resolv::DNS::Requester::UnconnectedUDP.new.lazy_initialize.class',
      30 => 'PP.singleline_pp(/(a)/.match("a"), +"")',
      31 => 'PP.singleline_pp(/(a)/.match("a"), +"")',
      35 => 'Gem::BUNDLED_GEMS.warning?("csv", specs: {}).class',
      36 => ':loaded',
      37 => '[Forwardable::VERSION.frozen?, Forwardable::VERSION.equal?(-"1.4.0")]',
      38 => 'OpenURI::Options.frozen?',
      39 => ':loaded',
      40 => ':loaded',
      41 => 'Resolv::DNS.allocate_request_id("example", 53).class',
      42 => 'Resolv::DNS::Resource::ClassInsensitiveTypes.frozen?',
      43 => 'Resolv::MDNS::Addresses.frozen?',
      44 => 'UN::VERSION.frozen?',
      45 => 'YAML::LOADER_VERSION.frozen?',
      66 => 'Timeout.timeout(Complex(1, 2)) { 0 }',
      67 => 'opts = {}; def opts.key?(_k) = raise(TypeError); OpenURI.open_uri("file:///example", "w", opts)',
      134 => 's = +"-a"; OptionParser::Switch.new(nil, nil, [s]).compsys({}, {}) { |v, *| v << "!" }; s',
      150 => 'OptionParser::Switch.new(nil, nil, false, []).summarize {}',
      151 => 'OptionParser::Switch.new(nil, nil, [], false).summarize {}',
      152 => 'OptionParser::Switch.new(nil, nil, false, []).compsys({}, {}) {}',
      153 => 'OptionParser::Switch.new(nil, nil, [], false).compsys({}, {}) {}',
      155 => 'OptionParser.new.getopts([], false)',
      157 => 'Time.parse("2020-02-02", nil).strftime("%F")',
      160 => 'arg = +"abc"; def arg.[](r) = r.end; OptionParser::Switch.new(/a/).send(:parse_arg, arg) {}.first',
      164 => 'IPAddr.new("::ffff:127.0.0.1").to_s',
      168 => '$other = "renamed"; alias $PROGRAM_NAME $other; OptionParser.new.program_name',
      171 => 'OptionParser.new.parse!(["--no-such-option"])',
      180 => 'PP.singleline_pp(1).class',
      183 => 'Shellwords.split(%q{"})',
      185 => 'Gem::BUNDLED_GEMS::LIBDIR.encoding.name',
      186 => 'Gem::BUNDLED_GEMS::ARCHDIR.encoding.name',
      189 => 's = IPAddr.new("127.0.0.1").reverse; [s, s.encoding.name]',
      190 => 'IPAddr.new("::1").ip6_arpa.encoding.name',
      191 => 'IPAddr.new("::1").ip6_int.encoding.name',
      203 => 'p = OptionParser.new; sw = p.define("--name=STR") {}; sw.long[0] = sw.long[0].b; ' \
             'p.candidate("--name").map { |s| [s, s.encoding.name] }',
      204 => 's = +""; PP.new(s).object_group(Class.new.new) {}; s',
      228 => 'Timeout.timeout(Complex(1, 2)) { 0 }'
    }.freeze

    def initialize
      @inspector = Queneau::Inspector.new([])
      @rows = File.readlines(HeldScenarios::INVENTORY, chomp: true).drop(1)
    end

    def run(output, probes: PROBES)
      Dir.mktmpdir('stdlib-observations') do |dir|
        probes.each do |id, code|
          output.puts JSON.generate(compare(dir, id, code))
        end
      end
    end

    private

    def compare(dir, id, code)
      path, number, column, cop, group = @rows.fetch(id - 1).split(',')
      file = File.join(dir, File.basename(path))
      src, single, all = versions(path, number.to_i, column.to_i, cop)
      result = { id:, path:, line: number.to_i, cop:, code: }
      result[:before] = observe(file, src, code)
      result[:after] = observe(file, single, code)
      result[:batch] = observe(file, all, code) if group == 'shared-tail'
      result[:preloaded] = observe(file, single, code, '-rEnglish') if group == 'english'
      result
    end

    def versions(path, number, column, cop)
      src = File.read(path)
      all, fixes = @inspector.send(:investigate, path, src, [cop])
      hits = fixes.select { |fix| fix.line == number && fix.column + 1 == column && !fix.correction_safe }
      raise "expected a single Unsafe proposal for #{path}:#{number}" unless hits.one?

      [src, hits.first.corrector.rewrite, all]
    end

    def observe(file, source, code, *flags)
      File.write(file, source)
      script = <<~RUBY
        begin
          require ARGV.shift
          value = begin
            #{code}
          end
          STDERR.puts "RESULT " + value.inspect
        rescue StandardError, LoadError => e
          STDERR.puts "RESULT " + e.class.to_s + (e.is_a?(NameError) ? " (" + e.name.to_s + ")" : "")
        end
      RUBY
      env = { 'RUBYOPT' => nil, 'RUBYLIB' => nil }
      _, err, status = Open3.capture3(env, RbConfig.ruby, '-W0', *flags, '-e', script, file)
      raise err unless status.success? && err.lines.last&.start_with?('RESULT ')

      err.lines.last.chomp.delete_prefix('RESULT ')
    end
  end
end

CopAudit::StdlibObservations.new.run($stdout) if $PROGRAM_NAME == __FILE__
