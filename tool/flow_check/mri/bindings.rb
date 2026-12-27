# frozen_string_literal: true

# Compile a matrix of fixed signatures into a single IBF and compare the
# first live PC and locals, before the default argument expressions run.
module LiveBindings
  DRIVER = File.expand_path('../.lake/build/bin/frame-check', __dir__).freeze
  HELD = {
    named_block: 'x, &block', with_keyword: 'x, k: 2', with_post: 'x, *middle, y',
    with_forwarding: 'x, ...', anonymous_rest: 'x, *'
  }.freeze
  LAYOUTS = [0, 1, 2].product([0, 1, 2], [false, true], [false, true], [0, 3]).freeze

  def self.definition(name, layout)
    lead, opt, rest, uses_block, locals = layout
    params = Array.new(lead) { |i| "a#{i}" } + Array.new(opt) { |i| "b#{i} = #{i + 100}" }
    params << '*tail' if rest
    body = Array.new(locals) { |i| "temp#{i} = nil" }
    body.unshift('yield if block_given?') if uses_block
    body << (rest ? 'tail' : '[]')
    "def #{name}(#{params.join(', ')})\n  #{body.join("\n  ")}\nend\n"
  end

  def self.samples
    cases = LAYOUTS.each_with_index.to_h { |layout, i| ["method_#{i}", layout] }
    # Same numbers of leading, rest and local slots as OpenURI.open_uri.
    cases['open_like'] = [1, 0, true, true, 6]
    cases
  end

  def self.compile(dir)
    path = '<queneau-vm-test>'
    source = samples.map { |name, layout| definition(name, layout) }.join
    source << HELD.map { |name, params| "def #{name}(#{params}) = nil\n" }.join
    code = RubyVM::InstructionSequence.compile_prism(source, path, path, 1, specialized_instruction: false)
    file = File.join(dir, "bindings.#{code.source_hash}")
    File.binwrite(file, code.to_binary)
    puts file
    code.eval
  end

  def self.run(dir)
    compile(dir)
    samples.each do |name, (lead, opt, rest)|
      (lead..(rest ? 6 : lead + opt)).each do |size|
        warn "B #{name} #{size}"
        tail = Object.new.send(name, *Array.new(size) { |i| i + 11 })
        warn "T #{tail.join(' ')}"
      end
    end
  end

  def self.observe(trace)
    current = nil
    trace.lines.each_with_object({}) do |line, calls|
      kind, *rest = line.split
      case kind
      when 'B' then current = calls[[rest.first, rest.last.to_i]] = {}
      when 'L' then current['locals'] ||= rest.drop(1)
      when 'I' then current['pc'] ||= rest.first.to_i
      when 'T' then current['rest'] = rest
      end
    end
  end

  def self.check(ruby, dir)
    env = { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_CALLS' => '1', 'QUENEAU_TEST_UNWIND' => 'none',
            'QUENEAU_TEST_NESTED' => nil, 'QUENEAU_TEST_BRANCH_INTERRUPT' => nil,
            'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }
    file, trace, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples', dir)
    abort trace unless status.success?
    calls = observe(trace)
    data, err, status = Open3.capture3(DRIVER, '--bindings', file.chomp)
    abort err unless status.success?
    predicted = JSON.parse(data)
    compare(predicted, calls)
  end

  def self.compare(predicted, calls)
    names = samples.keys + HELD.keys.map(&:to_s)
    abort 'unexpected method signatures' unless predicted.keys.sort == names.sort
    predicted.each do |name, cases|
      cases.each_with_index do |expected, size|
        actual = calls[[name, size]]
        abort "#{name}(#{size}) actual=#{actual.inspect}, expected=#{expected.inspect}" unless actual == expected
      end
    end
    puts "#{calls.size} live entries for #{samples.size} signatures, #{HELD.size} unsupported layouts held"
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV.first == '--samples'
  LiveBindings.run(ARGV.fetch(1))
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require 'json'
  require 'tmpdir'
  Dir.mktmpdir('queneau-bindings') { |dir| LiveBindings.check(ARGV.fetch(0), dir) }
end
