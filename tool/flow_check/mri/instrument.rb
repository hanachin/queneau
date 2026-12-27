# frozen_string_literal: true

# Only use on a disposable, in-tree build of CRuby.
require 'fileutils'

dir = ARGV.fetch(0)
file = File.join(dir, 'compile.c')
code = File.binread(file)
unless code.include?('#include "queneau_probe.inc"')
  hooks = {
    'struct ibf_dump_iseq_list_arg' => ['static void q_body(const rb_iseq_t *);', :before],
    'ibf_offset_t offset = ibf_dump_iseq_each(args->dump, iseq);' => ['    q_body(iseq);', :before],
    'ibf_dump_object_list_i(st_data_t key, st_data_t val, st_data_t ptr)' => [nil, :check],
    'ibf_offset_t offset = ibf_dump_object_object(args->dump, obj);' => ['    q_literal(obj);', :before],
    'ibf_dump_write(dump, &header, sizeof(header));' => ['    q_begin(iseq);', :before],
    'ibf_dump_object_list(dump, &header.global_object_list_offset, &header.global_object_list_size);' =>
      ['    q_finish(dump);', :after]
  }
  hooks.each do |line, (hook, position)|
    pattern = /^ *#{Regexp.escape(line)}$/
    abort "unexpected CRuby source at #{line}" unless code.scan(pattern).size == 1
    next if position == :check

    code.sub!(pattern) { |match| position == :before ? "#{hook}\n#{match}" : "#{match}\n#{hook}" }
  end
  marker = "static int\nibf_dump_object_list_i("
  abort 'missing object iterator' unless code.sub!(marker, "#include \"queneau_probe.inc\"\n#{marker}")
  File.binwrite(file, code)
end
FileUtils.cp(File.join(__dir__, 'probe.inc'), File.join(dir, 'queneau_probe.inc'))
FileUtils.touch(file)

vm = File.join(dir, 'vm.c')
code = File.binread(vm)
unless code.include?('#include "queneau_live.inc"')
  start = '#include "vm_insnhelper.c"'
  stop = '#include "vm_exec.c"'
  abort 'unexpected VM dispatch' unless code.sub!(start, "#include \"queneau_live.inc\"\n#{start}")
  abort 'missing VM loop' unless code.sub!(stop, <<~C.chomp)
    #{stop}
    #undef RUBY_VM_CHECK_INTS
    #define RUBY_VM_CHECK_INTS(ec) rb_vm_check_ints(ec)
    #undef DEBUG_ENTER_INSN
    #define DEBUG_ENTER_INSN(name)
  C
  File.binwrite(vm, code)
end
FileUtils.cp(File.join(__dir__, 'live.inc'), File.join(dir, 'queneau_live.inc'))
FileUtils.touch(vm)

# rb_vm_pop_frame is also called on exceptional exit, when there is no
# leave instruction to mark the poll. Keep its marker separate.
helper = File.join(dir, 'vm_insnhelper.c')
code = File.binread(helper)
unless code.include?('q_method_pushed(cfp);')
  push = "    ec->cfp = cfp;\n"
  abort 'unexpected frame push' unless code.scan(push).size == 1

  code.sub!(push, "#{push}    if ((type & VM_FRAME_MAGIC_MASK) == VM_FRAME_MAGIC_METHOD) q_method_pushed(cfp);\n")
  File.binwrite(helper, code)
end
unless code.include?('q_unwind_pop(ec->cfp);')
  pop = "rb_vm_pop_frame(rb_execution_context_t *ec)\n{\n"
  abort 'missing frame pop' unless code.sub!(pop, "#{pop}    q_unwind_pop(ec->cfp);\n")
  File.binwrite(helper, code)
end
