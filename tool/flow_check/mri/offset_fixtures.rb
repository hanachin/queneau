# frozen_string_literal: true

# Compile the library change alongside controls. The library itself
# is the only one of these programs evaluated by the execution test.
module OffsetFixtures
  NAME = 'lib/shellwords.rb'
  SOURCE = 'f71780046c116b39261d5eeca41015b08e488a60794257e686b98380926455f5'
  CALL = '$~.begin(0)'
  CASES = {
    'direct' => CALL, 'capture' => '$~.begin(1)', 'second' => '$~.begin(2)',
    'negative' => '$~.begin(-1)', 'finish' => '$~.end(0)', 'index' => '$~[0]',
    'other' => '$!.begin(0)', 'bound' => 'v.begin(0)', 'local' => '$~.begin(v)',
    'empty' => '$~.begin', 'extra' => '$~.begin(0, 1)', 'nested' => '$~.next.begin(0)',
    'keywords' => '$~.begin(index: 0)', 'splat' => '$~.begin(*v)', 'callback' => '$~.begin(0) { v }',
    'receiver' => '(v || $~).begin(0)', 'optional' => '$~&.begin(0)', 'choice' => '$~.begin(v || 0)',
    'guard' => '($~.begin(0) if v)'
  }.freeze
  PATHS = {
    'later' => '$~[0]', 'another' => '$~.begin(1)', 'two' => '$~.begin(0); $~.begin(1)',
    'otherLocal' => 'y = $~[0]', 'poll' => 'v.run if v', 'written' => 'b = 7',
    'branch' => 'b = $~.begin(0) if v', 'rescued' => 'begin; v.run; rescue; retry; end'
  }.freeze

  def self.original(root)
    File.binread(File.join(root, NAME))
  end

  def self.pair(src)
    old = 'b > 0'
    raise 'missing comparison' unless src.scan(old).size == 1

    [src, src.sub(old, 'b.positive?')]
  end

  def self.pairs(root)
    rows = { 'shell' => pair(original(root)) }
    CASES.each { |name, call| rows[name] = pair("def f(v); b = #{call}; b > 0; end") }
    PATHS.each { |name, path| rows[name] = pair("def f(v); b = #{CALL}; #{path}; b > 0; end") }
    rows['outer'] = pair("def f(v); v.each { b = #{CALL}; v = $~[0]; b > 0 }; end")
    rows['duplicated'] = pair("def f(v); return unless (b = #{CALL}); b > 0; end")
    rows['redirect'] = pair("def f(v); b = #{CALL}; b > 0; end")
    rows['redirect'][1].sub!(CALL, '$~.end(0)')
    rows['different'] = pair("def f(v); b = #{CALL}; b > 0; end")
    rows['different'][1].sub!(CALL, '$~.begin(1)')
    rows
  end

  def self.compile(src, path = NAME)
    RubyVM::InstructionSequence.compile_prism(src, path, path, 1, specialized_instruction: false)
  end

  def self.images(root, dir)
    pairs(root).each do |name, versions|
      puts name
      versions.each_with_index do |src, side|
        iseq = compile(src, name == 'shell' ? NAME : "lib/#{name}.rb")
        file = File.join(dir, "#{name}-#{side}.#{iseq.source_hash}")
        File.binwrite(file, iseq.to_binary)
        puts file
      end
    end
  end
end

OffsetFixtures.images(*ARGV) if $PROGRAM_NAME == __FILE__
