# frozen_string_literal: true

# Only this closed set of synthetic expressions is evaluated. The corpus
# reader in snapshot.rb never evaluates files passed to it.
def token(value)
  case value
  when nil then 'n'
  when true then 't'
  when false then 'f'
  when Integer then value.to_s
  else raise 'unexpected value'
  end
end

values = [nil, false, true, 0, 1, -7, 42]
inputs = ['x', 'y', 'nil', 'false', 'true', '0', '1', '-11', '42',
          'x&.nil?', 'x.nil?', '!x', 'x ||= y; x', 'x &&= y; x',
          'x, y = y, x; x', 'while x; x = y; y = nil; end; x',
          'begin; x = false; end while x; y',
          'if x; x = false; else; x = true; end; x',
          'case x; in y then return 1; in x then return 0; else return -1; end',
          'if x; return 42; else; return x; end']
%w[x y !x x.nil? x&.nil?].product(%w[x y 0 -3 nil true false]).each do |condition, value|
  inputs << "(#{condition}) && (#{value} || y)"
  inputs << "(#{condition}) || (#{value} && y)"
  inputs << "if #{condition}; #{value}; else; y; end"
  inputs << "unless #{condition}; #{value}; else; x; end"
end

puts values.map { |v| token(v) }.join(',')
inputs.each_with_index do |body, index|
  file = '<queneau-vm-test>'
  iseq = RubyVM::InstructionSequence.compile_prism("def queneau_vm_test(x, y); #{body}; end", file, file, 1)
  path = File.join(ARGV.fetch(0), "#{index}.#{iseq.source_hash}")
  File.binwrite(path, iseq.to_binary)
  puts path
  iseq.eval
  values.product(values).each do |x, y|
    warn "A #{token(x)} #{token(y)}"
    warn "R #{token(queneau_vm_test(x, y))}"
  end
end
