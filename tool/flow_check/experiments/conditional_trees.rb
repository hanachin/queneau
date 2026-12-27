# frozen_string_literal: true

require_relative 'site_inventory'

# A source-level oracle independent of ISeq generation and path search.
# Generate each binary tree over a fixed list of distinct, effectful
# calls. An operand of && can escape unchanged on the false side,
# and an operand of || on the true side. Intersect these constraints at
# every enclosing test. A non-boolean at a leaf with no such exit is fine.
class ConditionalTrees
  FLIP = { '&&' => '||', '||' => '&&' }.freeze
  BOTH = %i[falsy truthy].freeze
  POLL = 'unobserved-branch-polls'
  JUMP = 'unobserved-forward-jumps'
  NEGATE = 'boolean-negation'
  Tree = Data.define(:source, :exits, :run)
  VALUES = [nil, false, true, 0].freeze

  def self.combine(left, operator, right)
    retained = operator == '&&' ? [:falsy] : [:truthy]
    exits = left.exits.map { |sides| sides & retained } + right.exits
    call = if operator == '&&'
             ->(args) { left.run.call(args) && right.run.call(args) }
           else
             ->(args) { left.run.call(args) || right.run.call(args) }
           end
    Tree.new("(#{left.source} #{operator} #{right.source})", exits, call)
  end

  def self.trees(width, start = 1)
    return [Tree.new("q#{start}?", [BOTH], ->(args) { args.fetch(start - 1) })] if width == 1

    (1...width).flat_map do |i|
      left = trees(i, start)
      right = trees(width - i, start + i)
      left.product(FLIP.keys, right).map { |args| combine(*args) }
    end
  end

  # A truthy-only exit could allow nil too. Use the existing boolean
  # contract. The oracle checks that each declaration is needed without
  # claiming that this is the weakest possible contract.
  def self.needs(tree)
    tree.exits.each_with_index.filter_map do |exits, index|
      next if exits.empty?

      kind = exits.include?(:truthy) ? 'boolean' : 'non-nil'
      "#{kind}:q#{index + 1}?"
    end
  end

  def self.body(site, expr)
    case site
    when :tail then "def f; #{expr}; end"
    when :assign then "def f; value = #{expr}; end"
    when :argument then "def f; save(#{expr}); value; end"
    end
  end

  def self.variations(expr)
    # Even when a particular result agrees, a change of operand
    # order can change the trace of a call that raises.
    swapped = expr.gsub(/q[12]\?/, 'q1?' => 'q2?', 'q2?' => 'q1?')
    { same: expr, operator: expr.sub(/&&|\|\|/, FLIP), order: swapped, arity: expr.sub('q1?', 'q1?(42)') }
  end

  def initialize
    @groups = Hash.new { |h, k| h[k] = [] }
    @counts = Hash.new(0)
    @counts[:held] = 0
    @lost = []
  end

  def violates?(exits, value)
    return false if exits.empty? || [true, false].include?(value)

    exits.include?(:truthy) || value.nil?
  end

  def try_values(tree, entries, args)
    @counts[:inputs] += 1
    value = tree.run.call(args)
    missing = entries.select { |i| violates?(tree.exits[i], args[i]) }
    unless missing.empty?
      return missing.first if ![true, false].include?(value) && missing.size == 1

      return
    end
    raise [tree, args, value].inspect unless [true, false].include?(value)

    @counts[:satisfying] += 1
    nil
  end

  def exercise(tree)
    entries = tree.exits.each_index.to_a
    witnesses = VALUES.repeated_permutation(entries.size).filter_map { |args| try_values(tree, entries, args) }
    expected = entries.reject { |i| tree.exits[i].empty? }
    raise tree.source unless expected == witnesses.uniq.sort

    @counts[:necessary] += expected.size
  end

  def add(tree, site, negative)
    expr = tree.source[1...-1]
    laws = [POLL]
    laws << JUMP unless site == :tail
    laws.concat(negative ? [NEGATE] : self.class.needs(tree))
    before = self.class.body(site, "#{expr} ? #{!negative} : #{negative}")
    self.class.variations(expr).each do |kind, variant|
      after = self.class.body(site, negative ? "!(#{variant})" : variant)
      @groups[laws] << [kind, before, after]
      next unless kind == :same

      laws.each { |law| @groups[laws - [law]] << [:missing, before, after] }
    end
  end

  def check(worker, options, sample)
    kind, before, after = sample
    result = worker.verifier(before, 'example.rb', **options.policy).compare(after)
    if kind == :same
      @lost << [before, after, options.assume] unless result.matched_by
      @counts[result.matched_by ? :accepted : :held] += 1
    else
      raise [kind, before, after, options.assume, result.matched_by].inspect if result.matched_by

      @counts[kind] += 1
    end
  end

  def check_group(laws, samples)
    opts = Queneau::ComparisonOptions.new
    parser = OptionParser.new
    opts.register(parser)
    parser.parse(['--lean', '--sources=iseq', "--assume=#{laws.join(',')}"])
    Queneau::VerificationPool.open(1, lean: SiteInventory::CHECKER, assume: opts.assume) do |pool|
      pool.map(samples) { |sample, worker| check(worker, opts, sample) }
    end
  end

  def measure(limit)
    Queneau::Bytecode.check!(parsers: [:prism], flow: true)
    2.upto(limit) do |width|
      trees = self.class.trees(width)
      @counts[:trees] += trees.size
      trees.each { |tree| exercise(tree) }
      trees.product(%i[tail assign argument], [false, true]).each { |args| add(*args) }
    end
    @groups.each { |laws, samples| check_group(laws, samples) }
    @lost.each { |row| warn JSON.generate(row) }
    @counts
  end
end

puts JSON.generate(ConditionalTrees.new.measure(Integer(ARGV.fetch(0, 5)))) if $PROGRAM_NAME == __FILE__
