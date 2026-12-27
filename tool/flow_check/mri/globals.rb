# frozen_string_literal: true

# Synthetic programs only. The child runs in isolation, including one
# case that changes the target of a global after the first read.
module LiveGlobals
  PATH = '<queneau-vm-test>'
  NAMES = { '$~' => '$LAST_MATCH_INFO', '$!' => '$ERROR_INFO', '$>' => '$DEFAULT_OUTPUT' }.freeze
  SOURCE = <<~RUBY
    def probe(value)
      /a/ =~ value
      record($~, $!, $>)
      begin
        raise ArgumentError
      rescue ArgumentError
        record($~, $!, $>)
        begin
          raise TypeError
        rescue TypeError
          record($~, $!, $>)
        end
        record($~, $!, $>)
      ensure
        record($~, $!, $>)
      end
      record($~, $!, $>)
    end
    def swap
      first = $source
      alias $alias_name $different
      [first, $source]
    end
  RUBY

  def self.compile(source)
    RubyVM::InstructionSequence.compile_prism(source, PATH, PATH, 1, specialized_instruction: false).eval
  end

  def self.run
    alternate = SOURCE.gsub(/\$[~!>]/, NAMES).gsub('$source', '$alias_name')
    [SOURCE, alternate].each_with_index do |src, i|
      compile(src)
      %w[a b].each do |value|
        @log = []
        probe(value)
        warn "R #{i} #{value} #{@log.join(' ')}"
      end
      compile(<<~RUBY)
        $source = 4
        $different = 5
        alias $alias_name $source
      RUBY
      warn "S #{i} #{swap.join(' ')}"
    end
  end

  def self.record(match, exception, output)
    @log << [match&.to_s, exception&.class, output.equal?($stdout)].join('/')
  end

  def self.expected(side, value, loaded)
    return Array.new(6, '//false') if side == '1' && !loaded

    match = value == 'a' ? 'a' : nil
    [nil, ArgumentError, TypeError, ArgumentError, nil, nil].map { |e| "#{match}/#{e}/true" }
  end

  def self.check(ruby, loaded)
    env = { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_UNWIND' => 'none',
            'QUENEAU_TEST_BRANCH_INTERRUPT' => nil, 'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }
    lib = File.expand_path('lib', File.dirname(ruby))
    pre = loaded ? ['-rEnglish'] : []
    _, trace, status = Open3.capture3(env, ruby, '--disable-gems', "-I#{lib}", *pre, __FILE__, '--samples')
    abort trace.lines.last(8).join unless status.success?

    compare(trace, loaded)
  end

  def self.compare(trace, loaded)
    lines = trace.lines.map(&:split)
    pairs = lines.select { |k, *| k == 'R' }
    abort 'missing fixtures' unless pairs.size == 4

    pairs.each do |_, side, value, *actual|
      want = expected(side, value, loaded)
      abort "globals #{[loaded, side, value, want, actual].inspect}" unless actual == want
    end
    swapped = lines.select { |k, *| k == 'S' }
    abort swapped.inspect unless swapped == [%w[S 0 4 4], %w[S 1 4 5]]

    lines.count { |kind, _, op, *| kind == 'I' && op == 'getglobal' }
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV.first == '--samples'
  LiveGlobals.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  count = [false, true].sum { |loaded| LiveGlobals.check(ARGV.fetch(0), loaded) }
  abort "missing getglobal observations: #{count}" unless count == 152
  puts "#{count} live global reads with nested handlers, alias rebinding and optional English"
end
