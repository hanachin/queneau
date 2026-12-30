#!/usr/bin/env bash
# Apply the remaining numeric edits in either order, using only the
# assumptions for the current step. Always start with the same Git tree.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
dir=$(realpath "${1:?usage: bash check_number_order.sh AUDIT_DIR CHECKER OUTPUT}")
checker=$(realpath "${2:?missing checker}")
mkdir "${3:?missing output directory}"
out=$(realpath "$3")
export BUNDLE_GEMFILE="$root/Gemfile"
export GIT_AUTHOR_DATE=2000-01-01T00:00:00Z GIT_COMMITTER_DATE=2000-01-01T00:00:00Z
q=(bundle exec ruby -I"$root/lib" "$root/exe/queneau" -j2 --explain
   "--lean=$checker" --sources=iseq,flow,guards)
base=$(cat "$dir/number29/cop/start")
test "$(git -C "$dir/number29/cop/work" rev-parse "$base^{tree}")" = e2bbca277580b2e35175c33573189c3c47f72b12
test "$(cat "$dir/number29/cop/tree")" = 491ee9687d1492919eda7597d43d54754afd6669
test "$(cat "$dir/number30/cop/tree")" = 75002486374e9a7cf3b86fe35bdec6f01646069f
test "$(cat "$dir/number36/cop/tree")" = 56cc15bdb02c78aa0913a44961a621f37dea97c4
test "$(cat "$dir/number37/cop/tree")" = d33794c584a0b4a7e7b47214fe1887a808c3c920
all=$(paste -sd, "$dir/37.used")
policy() {
  grep -E '^(number:|numeric-predicates$)' "$dir/$1.used" | paste -sd, -
}
both=$(policy 37)

step() {
  local group=$1 target=$2 before after laws
  before=$(git rev-parse HEAD)
  laws=$(policy "$group")
  "${q[@]}" "--assume=$laws" --only Style/NumericPredicate,Style/RedundantParentheses --commit=all > "$dest/$group.create"
  after=$(git rev-parse HEAD)
  test "$(git rev-parse HEAD^)" = "$before"
  test "$(git rev-parse 'HEAD^{tree}')" = "$(cat "$dir/number$target/cop/tree")"
  "${q[@]}" "--assume=$laws" --verify=all "$before..$after" > "$dest/$group.verify"
  cmp <(jq -cS 'select(.event=="complete") | .explanation' "$dest/$group.create") \
      <(jq -cS .explanation "$dest/$group.verify")
  jq -c '[.paths, ([.explanation[][].proof.sites[]] | length)]' "$dest/$group.verify"
}

for order in 30 36 37; do
  dest="$out/$order"
  mkdir "$dest"
  git clone --quiet --no-hardlinks "$dir/number29/cop/work" "$dest/work"
  (
    cd "$dest/work"
    git config core.hooksPath .git/local-hooks
    git config user.name Fixture
    git config user.email fixture@example.invalid
    git config commit.gpgsign false
    first=$(git rev-parse HEAD)
    test "$(git rev-parse 'HEAD^{tree}')" = "$(cat "$dir/number29/cop/tree")"
    case "$order" in
      30) step 30 30; step 36 37 ;;
      36) step 36 36; step 30 37 ;;
      37) step 37 37 ;;
    esac
    for mode in cop all; do
      "${q[@]}" "--assume=$both" "--verify=$mode" "$first..HEAD" > "$dest/added-$mode"
      "${q[@]}" "--assume=$all" "--verify=$mode" "$base..HEAD" > "$dest/whole-$mode"
    done
    jq -cS .explanation "$dest/added-all" > "$dest/proof"
    cmp "$out/30/proof" "$dest/proof"
    cmp "$dir/number37/all/checked" <(jq -cS .explanation "$dest/whole-all")
    test -z "$(git status --porcelain)"
    echo "$order verified at $(git rev-parse 'HEAD^{tree}')"
  )
done
