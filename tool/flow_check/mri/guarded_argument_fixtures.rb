# frozen_string_literal: true

# Controls for the call at method entry, including deceptively similar
# reads from a block after argument destructuring.
module GuardedArgumentFixtures
  def self.pairs
    methods_with_arguments.merge(blocks)
  end

  def self.methods_with_arguments
    {
      'secondArg' => ['y, st', 'st.blksize'],
      'sameName' => ['st, y', 'y.blksize'],
      'afterSend' => ['st, y', 'st.blksize; st.blksize'],
      'optional' => ['st = nil', 'st.blksize'],
      'indirect' => ['st, y', 'st.stat.blksize'],
      'otherSend' => ['st, y', 'st.size'],
      'oneArg' => ['st, y', 'st.blksize(y)'],
      'boundAgain' => ['st, y', 'st = y; st.blksize'],
      'defaultAfter' => ['st, y = 0', 'st.blksize'],
      'lead' => ['st, *rest', 'st.blksize'],
      'keyword' => ['kw:', 'kw.blksize'],
      'restOnly' => ['*rest', 'rest.blksize']
    }.to_h do |name, (params, call)|
      source = "def probe(#{params}); x = (#{call}); return nil unless x; x == 0; end"
      [name, [source, source.sub('x == 0', 'x.zero?')]]
    end
  end

  def self.blocks
    expr = 'x = st.blksize; next nil unless x; x == 0'
    {
      'block' => "def f(ys); ys.each { |st| #{expr} }; end",
      'lambda' => "->(st) { #{expr} }"
    }.transform_values { |source| [source, source.sub('x == 0', 'x.zero?')] }
  end
end
