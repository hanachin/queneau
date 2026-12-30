#!/usr/bin/env bash
# Replay both histories under every generating policy. Compare complete
# proofs on success and check for a held comparison on refusal.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
dir=$(realpath "${1:?usage: bash check_number_policies.sh AUDIT_DIR CHECKER OUTPUT [--file-numbers]}")
checker=$(realpath "${2:?missing checker}")
mkdir "${3:?missing output directory}"
out=$(realpath "$3")
export BUNDLE_GEMFILE="$root/Gemfile"

policies=(37 36 30 29)
case ${4:-} in
  '') ;;
  --file-numbers) policies+=(30-prime 32-gems 39-gems) ;;
  *) echo "unknown option: $4" >&2; exit 1 ;;
esac

# In this fixture the only interchangeable declarations are number:%
# and its exact file-specific versions. Translate the reference for each
# path, keeping the full proof including its instruction locations.
reference() {
  ruby "$root/tool/cop_audit/number_reference.rb" "$1" "$2" | jq -cS .
}

for source in "${policies[@]}"; do
  group="$dir/number$source"
  test "$(wc -l < "$dir/$source.used")" -eq "${source%%-*}"
  for history in cop all; do
    run="$group/$history"
    head -1 "$run/create.jsonl" | jq -r '.assume[]' | cmp - "$dir/$source.used"
    (
      cd "$run/work"
      start=$(cat "$run/start")
      test "$(git rev-parse "$start^{tree}")" = e2bbca277580b2e35175c33573189c3c47f72b12
      test "$(git rev-parse 'HEAD^{tree}')" = "$(cat "$run/tree")"
      test -z "$(git status --porcelain)"
      for target in "${policies[@]}"; do
        laws=$(paste -sd, "$dir/$target.used")
        for verify in cop all; do
          name="$source-$history-$target-$verify"
          file="$out/$name"
          ref="$run/checked"
          if [[ $verify == all ]]; then ref="$group/all/checked"; fi
          reference "$dir/$target.used" "$ref" > "$file.expected"
          # Rows follow verification order, paths within each row are sorted.
          missing=$(jq -cs --rawfile terms "$dir/$target.used" '
            if length == 0 then error("no reference steps") else . end |
            ($terms | split("\n")) as $allowed |
            [.[] | to_entries[] | .key as $path | .value[] |
              select(((.proof.assume // []) - $allowed) != []) |
              [$path,.before,.after]][0]
          ' "$file.expected")
          if [[ $source == "$target" ]]; then test "$missing" = null; fi
          code=0
          bundle exec ruby -I"$root/lib" "$root/exe/queneau" -j2 --explain \
            "--lean=$checker" --sources=iseq,flow,guards "--assume=$laws" \
            "--verify=$verify" "$start..HEAD" > "$file.jsonl" 2> "$file.err" || code=$?
          if [[ $missing != null ]]; then
            test "$code" = 2
            head -1 "$file.err" | jq -e --arg mode "$verify" --argjson want "$missing" '
              .event == "verification_failed" and .mode == $mode and
              ([.explanation | to_entries[] | .key as $path | .value[] |
                [$path,.before,.after,.status,.reason]] == [$want + ["held","ISeq"]])
            ' > /dev/null
            echo "$name held"
          else
            test "$code" = 0 && test ! -s "$file.err" || exit 1
            jq -cS .explanation "$file.jsonl" > "$file.proofs"
            cmp "$file.expected" "$file.proofs"
            echo "$name matched"
          fi
        done
      done
      test -z "$(git status --porcelain)"
    )
  done
done
