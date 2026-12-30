# frozen_string_literal: true

require_relative 'guarded_number_fixtures'

# Only the two-call snippet and the pinned FileUtils pair execute.
class GuardedCallFixtures
  PATH = GuardedNumberFixtures::PATH
  DISPATCH = %w[both stat raise skip nil false wrong].freeze
  CALLEE = 'def size(st); x = st.blksize; return nil unless x; x == 0; end'
  CALLS = {
    'minimal' => 'size(s.stat)',
    'explicit' => 'self.size(s.stat)',
    'changed' => 'size(s.other)',
    'oneArg' => 'size(s.stat(1))',
    'more' => 'size(s.stat, s.stat)',
    'via' => 'd = s.stat; size(d)',
    'mutate' => 'd = s.stat; d.update; size(d)',
    'chain' => 'size(s.stat.other)',
    'twoCalls' => 'size(s.stat); size(s.stat)',
    'mixed' => 'size(s.stat); size(s.other)',
    'branch' => 'size(s ? s.stat : s.other)',
    'bypass' => 'size(s || s.stat)',
    'conditional' => 'size(s&.stat)',
    'handler' => 'size((s.stat rescue nil))',
    'repeat' => '2.times { size(s.stat) }',
    'skip' => 'return nil unless s; size(s.stat)',
    'splat' => 'size(*[s.stat])',
    'converted' => 'size(*s.stat)',
    'target' => 'other(s.stat)',
    'explicitReceiver' => 's.size(s.stat)',
    'callback' => 'size(s.stat) { 1 }',
    'catch' => 'begin; size(s.stat); rescue; retry; end',
    'again' => 'size(s.stat) while s.more',
    'alternate' => 'size(s ? s.stat : s.stat)',
    'redefined' => 'size(s.stat)',
    'secondChange' => 'size(s.stat)'
  }.freeze
  def self.variants
    CALLS.to_h do |name, expr|
      src = "#{CALLEE}; def drive(s); #{expr}; end"
      src += '; class Shadow; def size(st); st; end; end' if name == 'redefined'
      src += "; #{CALLEE.sub('size(', 'other(')}" if name == 'secondChange'
      [name, [src, src.gsub('x == 0', 'x.zero?')]]
    end
  end

  def stat
    @n += 1
    raise IOError if @n == 2 && @mode == 'stat'

    Entry.new(@n, @mode)
  end

  # A separate result for each call to stat.
  class Entry
    def initialize(number, mode)
      @n = number
      @mode = mode
    end

    def blksize
      warn "V #{@n}"
      return nil if @n == 1 && @mode == 'skip'
      return 8 if @n == 1

      case @mode
      when 'raise' then raise IOError
      when 'nil' then nil
      when 'false' then false
      when 'wrong' then Object.new
      else 0
      end
    end
  end

  def run(mode)
    @mode = mode
    @n = 0
    answer = drive(self).inspect
  rescue IOError, Interrupt => e
    answer = e.class.name
  rescue NoMethodError => e
    raise unless e.name == :zero?

    answer = e.name.to_s
  ensure
    warn "R #{answer} #{@n}"
  end

  def self.compile(name, text)
    path = name == 'twoCalls' ? PATH : "lib/#{name}.rb"
    RubyVM::InstructionSequence.compile_prism(text, path, path, 1, specialized_instruction: false)
  end

  def self.write(folder, lib)
    files = { 'fileutils' => GuardedNumberFixtures.pairs(lib).fetch('fileutils') }.merge(variants)
    files.each do |name, sources|
      puts name
      sources.each_with_index do |text, side|
        image = compile(name, text)
        file = File.join(folder, "#{name}-#{side}.#{image.source_hash}")
        File.binwrite(file, image.to_binary)
        puts file
      end
    end
  end

  def self.execute(files)
    variants.fetch('twoCalls').each_with_index do |source, side|
      image = compile('twoCalls', source)
      abort 'changed fixture' unless image.to_binary == File.binread(files.fetch(side))

      image.eval
      DISPATCH.each do |mode|
        warn "S #{side} #{mode}"
        new.run(mode)
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.first == '--run'
    GuardedCallFixtures.execute(ARGV.drop(1))
  else
    GuardedCallFixtures.write(*ARGV)
  end
end
