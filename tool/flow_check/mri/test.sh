#!/bin/sh
# Run the fixed samples only on a fresh, instrumented MRI.
set -eu
ruby_path=${1:?path to the instrumented miniruby}
dir=$(dirname "$0")
for sample in \
  check live branches handlers nested repeats frames frame_moves parent_stores return_interrupt composed_calls mixed_frames scoped_polls \
  unpack bindings argument_frames block_calls number_inputs file_numbers number_stores guarded_numbers guarded_calls match_offsets optional_inputs value_paths dispatch_values \
  aliases cache omission conversion_omission globals moved ordering ordered_predicate ordered_arguments timeout_probe prepared filters identity \
  reads read_chain navigation retained_call array_offsets indexed_reads lexical_reads \
  interpolation copied_suffix forward_jumps branch_polls branch_choices boolean_results \
  nil_choices nil_dispatch guarded_dispatch nil_predicates suspended_reads suspended_arguments boolean_paths \
  redirected_tests shared_tail guard_paths guard_resumes local_states predicates yield_guards receiver_guards
do
  ruby "$dir/$sample.rb" "$ruby_path"
done
