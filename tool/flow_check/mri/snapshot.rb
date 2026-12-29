# frozen_string_literal: true

# Run with instrumented miniruby. Nothing here evaluates the compiled programs.
$VERBOSE = nil
directory = ARGV.shift
options = ENV['QUENEAU_SNAPSHOT_GENERIC'] ? { specialized_instruction: false } : {}
ARGV.each_with_index do |path, index|
  iseq = RubyVM::InstructionSequence.compile_prism(File.read(path), path, path, 1, options)
  stem = File.join(directory, "#{index}.#{iseq.source_hash}")
  begin
    GC.disable
    ENV['QUENEAU_SNAPSHOT'] = "#{stem}.mri"
    bytes = iseq.to_binary
  ensure
    ENV.delete('QUENEAU_SNAPSHOT')
    GC.enable
  end
  abort "unstable IBF for #{path}" unless bytes == iseq.to_binary
  File.binwrite(stem, bytes)
end
