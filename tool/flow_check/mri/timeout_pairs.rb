# frozen_string_literal: true

# These controls are compiled, never run. The extra numeric rule in
# the fifth case is accepted by the general checker but must preclude
# accounting for the whole file with the restricted theorem.
module TimeoutPairs
  CASES = {
    'two' => 'def f(sec); [0 > sec, 0 < sec]; end',
    'methods' => 'def a(sec); 0 == sec; end; def b(sec,k); 0 > sec; end',
    'rescue' => 'def f(sec); 0 > sec; rescue; [1].map { |sec| 0 < sec }; end',
    'extra' => 'def f(sec, n); [0 > sec, n < 0]; end',
    'wrong' => 'def f(sec, x); 0 > sec; end',
    'capture' => 'def f(sec); work { 0 > sec }; end',
    'call' => 'def f(x); 0 > x.sec; end',
    'direct' => 'def f(sec); sec < 0; end'
  }.freeze

  def self.images(dir)
    CASES.flat_map do |label, before|
      after = before.gsub('0 > sec', 'sec.negative?').gsub('0 < sec', 'sec.positive?')
                    .gsub('0 == sec', 'sec.zero?').sub('n < 0', 'n.negative?')
                    .sub('0 > x.sec', 'x.sec.negative?').sub('sec < 0', 'sec.negative?')
      after = after.sub('sec.negative?', 'x.negative?') if label == 'wrong'
      raise label if after == before

      images = [before, after].map.with_index do |text, side|
        source = RubyVM::InstructionSequence.compile_prism(text, 'orders.rb', 'orders.rb', 1,
                                                           specialized_instruction: false)
        name = File.join(dir, "#{label}-#{side}.#{source.source_hash}")
        File.binwrite(name, source.to_binary)
        name
      end
      [label, *images]
    end
  end
end
