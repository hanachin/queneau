# frozen_string_literal: true

# Compile only fixed fixtures. A class method gives every lambda a
# shareable self. The TracePoint belongs to the observer, outside the
# file under comparison. It can introduce a new capture after return.
module LocalStates
  OFFSETS = [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 29, 30, 31, 32, 33, 63, 64].freeze
  TAILS = { direct: 'value', other: '-> { flag }', capture: '-> { value }',
            nested: '-> { -> { value } }.call', late: 'value' }.freeze
  FORWARD = %w[unobserved-forward-jumps closed-captures].freeze

  module_function

  def assignment(side)
    if side.zero?
      "if flag\n  value = 1\nelse\n  value = 2\nend"
    else
      "value = if flag\n  1\nelse\n  2\n        end"
    end
  end

  def expression(kind, side, offset)
    locals = Array.new(offset) { |n| "pad#{n} = #{n}" }
    [*locals, assignment(side), TAILS.fetch(kind)].join("\n")
  end

  def definition(kind, side, offset = 0)
    body = expression(kind, side, offset).gsub("\n", "\n  ")
    "def self.probe(flag)\n  #{body}\nend\n"
  end

  def observe(target, input)
    env = nil
    trace = TracePoint.new(:return) { |t| env = t.binding if t.method_id == :probe && t.self == target }
    trace.enable { target.probe(input) }
    eval('-> { value }', env, __FILE__, __LINE__)
  end

  def outcome(kind, target, input)
    result = kind == :late ? observe(target, input) : target.probe(input)
    return result unless result.is_a?(Proc)

    Ractor.make_shareable(result).call
  rescue Ractor::IsolationError => e
    raise unless e.message.include?("'value' may be reassigned")

    :isolated
  end

  def expected(kind, input)
    value = input ? 1 : 2
    case kind
    when :direct then [value, value]
    when :other then [input, input]
    else [:isolated, value]
    end
  end

  def check
    counts = Hash.new(0)
    TAILS.each_key do |kind|
      OFFSETS.each do |n|
        pair = [0, 1].map { |side| Class.new.tap { |t| t.class_eval(definition(kind, side, n)) } }
        [nil, false, true, 0].each do |input|
          results = pair.map { |target| outcome(kind, target, input) }
          raise [kind, n, input, results].inspect unless results == expected(kind, input)

          counts[kind] += 1
        end
      end
    end
    counts
  end
end

p LocalStates.check if $PROGRAM_NAME == __FILE__
