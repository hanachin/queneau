#!/usr/bin/env bash
set -euo pipefail
# Reuse the isolated histories from check_history.sh. Each trial removes
# just one declaration and checks the path and the actual Git revisions.
root=$(cd "$(dirname "$0")/../.." && pwd)
audit=${1:?usage: bash check_local_history.sh HISTORY_DIR}
audit=$(cd "$audit" && pwd)
export BUNDLE_GEMFILE="$root/Gemfile"
checker="$root/tool/flow_check/.lake/build/bin/flow-check"
base=$(git -C "$audit/base" rev-parse HEAD)
test "$(git -C "$audit/base" rev-parse 'HEAD^{tree}')" = ec37ad9861b2d1080bf618978057e7048badf0f0
test "$(git -C "$audit/details-cop" rev-parse 'HEAD^{tree}')" = ba7bb3f11beee0f323907efa843f10892817456a
test "$(git -C "$audit/details-all" rev-parse 'HEAD^{tree}')" = ba7bb3f11beee0f323907efa843f10892817456a

for law in non-false:local:not_style non-false:local:now nil-result:respond_to?/sym/getlocal:false; do
  name=Style/SafeNavigation
  path=lib/time.rb
  record=11
  case "$law" in
    *not_style) path=lib/optparse.rb; record=49 ;;
    nil-result:*) name=Lint/RedundantSafeNavigation ;;
  esac
  target=$(git -C "$audit/details-cop" log -1 --format=%H --grep="^Fix $name$")
  test -n "$target"
  grep -Fqx "$law" "$root/tool/cop_audit/stdlib-assumptions.txt"
  laws=$(grep -Fvx "$law" "$root/tool/cop_audit/stdlib-assumptions.txt" | paste -sd,)
  for tag in parent endpoints combined; do
    mode=all
    range="$base..HEAD"
    repo="$audit/details-cop"
    case "$tag" in
      parent) mode=cop; range="$target^..$target" ;;
      combined) repo="$audit/details-all" ;;
    esac
    (
      cd "$repo"
      left=$(git rev-parse "${range%..*}")
      right=$(git rev-parse "${range#*..}")
      status=0
      out=$(bundle exec ruby -I"$root/lib" "$root/exe/queneau" "--lean=$checker" --sources=iseq,flow,guards \
             --explain "--assume=$laws" "--verify=$mode" "$range" 2>&1) || status=$?
      if [[ $status != 2 ]]; then echo "$out" >&2; exit 1; fi
      printf '%s\n' "$out" | sed -n '1p' |
        jq -ce --arg tag "$tag" --arg law "$law" --arg path "$path" --arg mode "$mode" \
          --arg base "$left" --arg tip "$right" --argjson record "$record" '
          select(.event=="verification_failed" and .mode==$mode) |
          select(.base==$base and .commit==$tip) |
          .explanation[$path][] | select(.status=="held" and .reason=="ISeq") |
          select($tag!="parent" or .proof.difference.record==$record) |
          {tag:$tag,removed:$law,path:$path,before,after,first_difference:.proof.difference.record}'
    )
  done
done
