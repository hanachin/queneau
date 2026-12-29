#!/usr/bin/env bash
# Use two independent copies of the distribution, before any rubocop -a.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
sample=${1:?usage: bash check_pristine.sh MRI_SOURCE_OR_--gems CHECKER OUTPUT [JOBS]}
checker=$(realpath "${2:?missing checker}")
mkdir "${3:?missing output directory}"
out=$(cd "$3" && pwd)
jobs=${4:-1}
only=()
if [[ $sample == --gems ]]; then
  ruby "$root/tool/cop_audit/frame_gems.rb" "$out/base" > "$out/roots"
  expected=c490cd325784909475b44c0c40d3a578ec484ca5
  new_cops=enable
  only=(--only=Style/GuardClause,Style/ParallelAssignment,Style/RedundantReturn)
else
  mkdir -p "$out/base/lib"
  cp "$sample"/lib/*.rb "$out/base/lib/"
  expected=5309fd7a9fe63e3551da637637ad7bb398fb1232
  new_cops=disable
fi
printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: %s\n' "$new_cops" > "$out/base/.rubocop.yml"
export BUNDLE_GEMFILE="$root/Gemfile"
export GIT_AUTHOR_DATE=2000-01-01T00:00:00Z GIT_COMMITTER_DATE=2000-01-01T00:00:00Z
q=(bundle exec ruby -I"$root/lib" "$root/exe/queneau" "-j$jobs" --explain
   "--lean=$checker" --sources=iseq,flow,guards)

capture() {
  local name=$1 code=0
  shift
  { time "${q[@]}" "$@" > "$dest/$name.jsonl" 2> "$dest/$name.err"; } 2> "$dest/$name.time" || code=$?
  if [[ $code != 0 ]]; then cat "$dest/$name.err" >&2; fi
  return "$code"
}

for mode in cop all; do
  dest="$out/$mode"
  mkdir "$dest"
  cp -R "$out/base" "$dest/work"
  (
    cd "$dest/work"
    git init -q --object-format=sha1 -b main
    git config core.hooksPath .git/local-hooks
    git config user.name Fixture
    git config user.email fixture@example.invalid
    git config commit.gpgsign false
    git add -f -- .
    git commit -qm distribution
    test "$(git rev-parse 'HEAD^{tree}')" = "$expected"
    start=$(git rev-parse HEAD)
    echo "$start" > "$dest/start"
    capture create "${only[@]}" "--commit=$mode" || {
      test "$(git rev-parse HEAD)" = "$start"
      test -z "$(git status --porcelain)"
      echo "$mode failed and left the original checkout intact" >&2
      exit 2
    }
    git rev-parse 'HEAD^{tree}' > "$dest/tree"
    capture verify "--verify=$mode" "$start..HEAD"
    if [[ $mode == cop ]]; then
      capture direct --verify=all "$start..HEAD"
      jq -cSs 'map(select(.event=="step")) | reverse[] | .explanation' "$dest/create.jsonl" > "$dest/made"
    else
      capture parents --verify=cop "$start..HEAD"
      jq -cS 'select(.event=="complete") | .explanation' "$dest/create.jsonl" > "$dest/made"
    fi
    test -s "$dest/made"
    jq -cS '.explanation' "$dest/verify.jsonl" > "$dest/checked"
    cmp "$dest/made" "$dest/checked"
    test -z "$(git status --porcelain)"
  )
done
cmp "$out/cop/tree" "$out/all/tree"
jq -cS '.explanation' "$out/cop/direct.jsonl" > "$out/cop/ends"
jq -cS '.explanation' "$out/all/parents.jsonl" > "$out/all/ends"
cmp "$out/cop/ends" "$out/all/checked"
cmp "$out/all/ends" "$out/all/checked"
echo "Both histories verified at $(cat "$out/all/tree")"
