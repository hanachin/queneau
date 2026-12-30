#!/usr/bin/env bash
# Replay both histories under every generating policy. Compare complete
# proofs on success and check for a held comparison on refusal.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
dir=$(realpath "${1:?usage: bash check_number_policies.sh AUDIT_DIR CHECKER OUTPUT}")
checker=$(realpath "${2:?missing checker}")
mkdir "${3:?missing output directory}"
out=$(realpath "$3")
export BUNDLE_GEMFILE="$root/Gemfile"

for source in 37 36 30 29; do
  group="$dir/number$source"
  for history in cop all; do
    run="$group/$history"
    (
      cd "$run/work"
      start=$(cat "$run/start")
      test "$(git rev-parse "$start^{tree}")" = e2bbca277580b2e35175c33573189c3c47f72b12
      test "$(git rev-parse 'HEAD^{tree}')" = "$(cat "$run/tree")"
      test -z "$(git status --porcelain)"
      for target in 37 36 30 29; do
        test "$(wc -l < "$dir/$target.used")" -eq "$target"
        laws=$(paste -sd, "$dir/$target.used")
        for verify in cop all; do
          name="$source-$history-$target-$verify"
          file="$out/$name"
          code=0
          bundle exec ruby -I"$root/lib" "$root/exe/queneau" -j2 --explain \
            "--lean=$checker" --sources=iseq,flow,guards "--assume=$laws" \
            "--verify=$verify" "$start..HEAD" > "$file.jsonl" 2> "$file.err" || code=$?
          if grep -Fvxqf "$dir/$target.used" "$dir/$source.used"; then
            test "$code" = 2
            head -1 "$file.err" | jq -e '.event=="verification_failed" and
              any(.explanation[][]; .status=="held" and .reason=="ISeq")' > /dev/null
            echo "$name held"
          else
            test "$code" = 0 && test ! -s "$file.err" || exit 1
            ref="$run/checked"
            if [[ $verify == all ]]; then ref="$group/all/checked"; fi
            jq -cS .explanation "$file.jsonl" > "$file.proofs"
            cmp "$ref" "$file.proofs"
            echo "$name matched"
          fi
        done
      done
      test -z "$(git status --porcelain)"
    )
  done
done
