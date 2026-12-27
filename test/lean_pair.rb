# frozen_string_literal: true

# Compile both original sources. Only Lean consumes the optionally
# mutated bytes. The instrumented VM always uses the fixed fixtures.
module LeanPair
  def check(left, right, laws = self.class::LAWS)
    Dir.mktmpdir do |dir|
      paths = [left, right].each_with_index.map do |text, i|
        body = Queneau::Lean::Binary.compile(text, 'example.rb', specialized_instruction: false)
        path = File.join(dir, "#{i}.#{body.stamp}")
        File.binwrite(path, block_given? && i == 1 ? yield(body.bytes.dup) : body.bytes)
        path
      end
      out, err, status = Open3.capture3(self.class::DRIVER, *paths, *laws)
      assert status.success?, err
      JSON.parse(out)
    end
  end
end
