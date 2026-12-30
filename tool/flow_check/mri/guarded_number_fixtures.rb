# frozen_string_literal: true

require_relative 'guarded_argument_fixtures'

# Only SECOND, KEYED and the four ACCESS snippets are executed here.
# The two distribution files run separately in guarded_time.rb and guarded_files.rb.
class GuardedNumberFixtures
  PATH = '<queneau-vm-test>'
  TIME = '50baad04e6bc544813fc1d503ae3decc73b6b7638c9d8944b6e007dda83a1c06'
  ACCESS = %w[afterGuard afterReturn fall sideExit].freeze
  SECOND = 'def probe(st, y); x = st.blksize; return nil unless x; st.blksize; x == 0; end'
  KEYED = 'def probe(st, y); x = st[:seconds]; return nil unless x; st[:zone]; x < 0; end'
  ZONE = <<~RUBY
    require 'date'

    def zero_zone?(input)
      fields = Date._strptime(input, '%z')
      zone = fields[:zone]
      return nil unless zone

      zone == 0
    end

    p zero_zone?('+0000')
  RUBY
  GUARDS = {
    'drop' => '', 'other' => 'return nil unless st',
    'late' => 'return nil unless x; x = st.other',
    'join' => 'x = st.other if st; return nil unless x',
    'revisit' => 'x = st.blksize if st; return nil unless x',
    'bypass' => 'return nil unless x || st', 'notnil' => 'return nil if x.nil?'
  }.freeze

  # Statements between st.lookup and d[:seconds].
  PATHS = {
    'afterGuard' => 'raise("empty") unless d;',
    'afterReturn' => 'return nil unless d;',
    'fall' => 'if d then',
    'clobber' => 'd[:seconds] = y;',
    'clobberAfter' => 'raise("empty") unless d; d[:seconds] = y;',
    'clobberPath' => 'd[:seconds] = y if y;',
    'call' => 'st.note;',
    'testY' => 'raise("empty") unless y;',
    'sideExit' => 'st.warn unless d;',
    'branchY' => 'return nil unless y;',
    'alias' => 'a = d; a[:seconds] = y;',
    'reassign' => 'd = st.other;',
    'nilTest' => 'raise("empty") if d.nil?;',
    'rescueRead' => 'begin; st.note; rescue; st.note; end;',
    'again' => 'while y; y = st.note; end;'
  }.freeze

  def self.pairs(lib)
    rows = {}
    if lib
      fileutils = File.binread(File.join(lib, 'fileutils.rb'))
      time = File.binread(File.join(lib, 'time.rb'))
      rows['fileutils'] = [fileutils, fileutils.sub('return nil if s == 0', 'return nil if s.zero?')]
      rows['time'] = [time, time.sub('if seconds < 0', 'if seconds.negative?')]
    end
    rows['second'] = [SECOND, SECOND.sub('x == 0', 'x.zero?')]
    rows['keyed'] = [KEYED, KEYED.sub('x < 0', 'x.negative?')]
    return rows unless lib

    mutations(rows).merge(projections, GuardedArgumentFixtures.pairs)
  end

  def self.tables
    versions = {
      'sourced' => '', 'different' => 'd = st.fallback if st;',
      'bypassKey' => '', 'substitute' => 'd = st.other;'
    }
    versions.to_h do |name, extra|
      key = name == 'bypassKey' ? 'st ? :seconds : :zone' : ':seconds'
      source = "def f(st); d = st.lookup; #{extra} x = d[#{key}]; return nil unless x; x < 0; end"
      [name, [source, source.sub('x < 0', 'x.negative?')]]
    end
  end

  def self.projections
    PATHS.to_h do |name, middle|
      source = "def probe(st, y); d = st.lookup; #{middle} x = d[:seconds]; return nil unless x; x < 0; end"
      source += '; end' if name == 'fall'
      [name, [source, source.sub('x < 0', 'x.negative?')]]
    end
  end

  def self.mutations(rows)
    rows['otherKey'] = rows.fetch('keyed').map { |src| src.sub(':seconds', ':zone') }
    # Both files use the same local name and the same send instructions.
    rows['zone'] = [ZONE, ZONE.sub('zone == 0', 'zone.zero?')]
    rows['seconds'] = rows.fetch('zone').map do |src|
      src.sub('[:zone]', '[:seconds]').sub("'%z'", "'%s'").sub("'+0000'", "'1'")
    end
    rows.merge!(tables)
    GUARDS.each do |name, guard|
      source = "def probe(st); x = st.blksize; #{guard}; x == 0; end"
      rows[name] = [source, source.sub('x == 0', 'x.zero?')]
    end
    rows['changedKey'] = [KEYED, rows.fetch('otherKey').last]
    rows['changedPredicate'] = [KEYED, KEYED.sub('x < 0', 'x.positive?')]
    rows
  end

  def [](key)
    @events << key
    raise IOError if @events.size == 1 && @mode == 'early'
    raise IOError if @events.size == 2 && @mode == 'late'
    return '+0900' if @events.size == 2

    { 'zero' => 0, 'neg' => -1, 'nil' => nil, 'false' => false, 'other' => Object.new, 'late' => 0 }.fetch(@mode)
  end

  def blksize
    self[:blksize]
  end

  def traced
    watch = TracePoint.new(:line, :c_return) do |event|
      if event.event == :line && event.method_id == :probe && event.path == PATH
        @queneau_scope = event.binding
      elsif event.event == :c_return && event.method_id == :local_variable_set &&
            event.self.equal?(@queneau_scope) && ENV['QUENEAU_TEST_UNWIND'] == 'swap'
        @queneau_scope.local_variable_set(:x, @mode == 'zero' ? -1 : 0)
      end
    end
    watch.enable { probe(self, 17) }
  end

  def observe(mode)
    @events = []
    @mode = mode
    result = (ENV.key?('QUENEAU_TEST_BRANCH_WRITE') ? traced : probe(self, 17)).inspect
  rescue NoMethodError => e
    result = "missing-#{e.name}"
  rescue Interrupt, IOError => e
    result = e.class.name
  ensure
    warn "R #{result} #{@events.join(',')}"
  end

  def self.execute(dir, lib = nil)
    pairs(lib).each do |name, sources|
      live = %w[second keyed].include?(name)
      path = live || ACCESS.include?(name) ? PATH : "lib/#{name}.rb"
      puts name
      sources.each_with_index do |body, side|
        image = RubyVM::InstructionSequence.compile_prism(body, path, path, 1, specialized_instruction: false)
        file = File.join(dir, "#{name}-#{side}.#{image.source_hash}")
        File.binwrite(file, image.to_binary)
        puts file
        next unless live

        image.eval
        %w[zero neg nil false early late other].each do |mode|
          warn "S #{name} #{side} #{mode}"
          new.observe(mode)
        end
      end
    end
  end
end

GuardedNumberFixtures.execute(*ARGV) if $PROGRAM_NAME == __FILE__
