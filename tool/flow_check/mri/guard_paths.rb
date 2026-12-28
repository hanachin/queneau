# frozen_string_literal: true

# Only these fixed inputs run on the test MRI. The ordinary checker never
# evaluates the source text or assumes that a Ruby send is pure.
class GuardPaths
  PATH = '<queneau-vm-test>'
  INTERNAL = { test: 'x&.to_s if x', copy: 'if x; y=x; y&.to_s; end',
               write: '(y = false)&.to_s', retest: 'y=x ? 1 : nil; y&.to_s if y',
               assignment: 'if (y = read(x)); y&.to_s; end',
               transferred: 'if (y = read(x)); z=y; z&.to_s; end',
               source: 'if (y = x); x&.to_s; end',
               chain: 'if (z = y = x); x&.to_s; end',
               sibling: 'y=x; z=y; y=nil; x&.to_s if z',
               assigned_receiver: 'remember(binding); if (y=x); return 42 if x&.respond_to?(audit); end; 0',
               receiver: 'remember(binding); if x; return 42 if x&.respond_to?(audit); end; 0' }.freeze
  SUSPENDED = { join: 'y=x ? false : 1; y&.to_s', direct: '(x ? false : 1)&.to_s',
                raises: 'y=x ? false : 1; y&.missing_name' }.freeze
  HOLD = { left_nil: 'y=x ? nil : 1; y&.to_s', right_nil: 'y=x ? false : nil; y&.to_s',
           capture: 'if x; audit { x=nil }; x&.to_s; end',
           binding: 'if x; @env=binding; replace; x&.to_s; end',
           overwritten: 'if (y = read(x)); y=nil; y&.to_s; end',
           second_read: 'if (y = read(x)); read(nil)&.to_s; end',
           old_source: 'y=x; x=nil; x&.to_s if y',
           old_copy: 'y=x; y=nil; y&.to_s if x',
           copied_capture: 'if (y=x); audit { x=nil }; x&.to_s; end',
           copy_retry: 'if (y=x); begin; v=x&.to_s; again; v; rescue Again; x=nil; retry; end; end',
           reread: 'remember(binding); if x; name = audit; return 42 if x&.respond_to?(name); end; 0',
           retry: 'begin; y=x&.to_s; again; y; rescue Again; x=nil; retry; end' }.freeze
  FORMS = INTERNAL.merge(SUSPENDED, HOLD).freeze
  INPUTS = { yes: true, no: false, none: nil }.freeze

  class Again < StandardError; end

  def read(value)
    @log << :read
    value
  end

  def remember(scope)
    @env = scope
  end

  def audit
    @log << :audit
    return yield if block_given?

    @env.local_variable_set(:x, nil)
    :itself
  end

  def replace
    @log << :replace
    @env.local_variable_set(:x, nil)
  end

  def again
    @log << :again
    raise Again if @log.size == 1
  end

  def result(value)
    @log = []
    probe(value).inspect
  rescue Interrupt, NoMethodError => e
    e.class.name
  end

  def run(input)
    "#{result(input)} #{@log.join(',')}"
  end

  def self.source(expr, side)
    body = side.zero? ? expr : expr.gsub('&.', '.')
    "class GuardPaths; def probe(x); #{body}; end; end"
  end

  def self.samples
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    FORMS.each do |kind, text|
      2.times do |side|
        RubyVM::InstructionSequence.compile_prism(source(text, side), PATH, PATH, 1, options).eval
        INPUTS.each do |name, input|
          warn "S #{kind} #{side} #{name}"
          warn "R #{new.run(input)}"
        end
      end
    end
  end

  def self.check_positive(rows, kind, input, inject)
    observed = rows.fetch([kind, 0, input])
    abort "changed #{kind} #{input} #{inject}" unless observed == rows.fetch([kind, 1, input])
    polls, (result,) = observed
    abort "missing interrupt #{observed.inspect}" if inject.positive? && polls.size >= inject && result != 'Interrupt'
    return unless SUSPENDED.key?(kind) && input == :yes

    check_join(kind, polls, result, inject)
  end

  def self.check_join(kind, polls, result, inject)
    abort "lost suspended false #{polls.inspect}" unless polls == ['jf']
    return unless inject.zero?

    expected = kind == :raises ? 'NoMethodError' : '"false"'
    abort "did not dispatch on false at #{kind}" unless result == expected
  end

  def self.check(rows, inject)
    INTERNAL.merge(SUSPENDED).each_key do |kind|
      INPUTS.each_key { |input| check_positive(rows, kind, input, inject) }
    end
    check_receivers(rows, inject)
    check_controls(rows) if inject.zero?
  end

  def self.check_receivers(rows, inject)
    # audit changes x to nil. The receiver of x.respond_to?(audit)
    # is already on the stack. A later read sees the new value.
    called = [[], %w[42 audit]]
    abort 'wrong saved receiver' unless rows.fetch([:receiver, 0, :yes]) == called
    abort 'wrong receiver after copy' unless rows.fetch([:assigned_receiver, 0, :yes]) == called
    abort 'missing call on nil' unless rows.fetch([:reread, 1, :yes]) == called

    before = [[%w[nn n], %w[0 audit]], [%w[nn], %w[Interrupt audit]], [%w[nn n], %w[Interrupt audit]]]
    abort 'missing poll after reread' unless rows.fetch([:reread, 0, :yes]) == before.fetch(inject)
  end

  def self.check_controls(rows)
    HOLD.except(:reread).each_key do |kind|
      input = kind == :right_nil ? :no : :yes
      old, new_result = [0, 1].map { |side| rows.fetch([kind, side, input]).last }
      abort "unexpected control #{kind}" unless old.first == 'nil' && new_result.first == '""'
      abort 'retry path missing' if %i[retry copy_retry].include?(kind) && old.last != 'again,again'
      abort 'expected a second call' if kind == :second_read && old.last != 'read,read'
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  GuardPaths.samples
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: [0, 1, 2], jumps: true) do |rows, inject|
    GuardPaths.check(rows, inject)
  end
  puts "#{count} guard paths with stack writes, jumps, exceptions, interrupts and retry"
end
