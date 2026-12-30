#!/usr/bin/env bash
# Reproduce the fixed MRI 4.1.0preview2 sample in four isolated histories.
# The declarations below describe a measurement, not a recommended policy.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
mri=${1:?usage: bash check_history.sh MRI_SOURCE [JOBS]}
jobs=${2:-1}

export BUNDLE_GEMFILE="$root/Gemfile"
checker="$root/tool/flow_check/.lake/build/bin/flow-check"
laws=$(paste -sd, "$root/tool/cop_audit/stdlib-assumptions.txt")
audit=$(mktemp -d)
echo "History audit in $audit"
mkdir -p "$audit/base/lib"
cp "$mri"/lib/*.rb "$audit/base/lib/"
printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n' > "$audit/base/.rubocop.yml"
export GIT_AUTHOR_DATE='2000-01-01T00:00:00Z' GIT_COMMITTER_DATE='2000-01-01T00:00:00Z'
(
  cd "$audit/base"
  bundle exec rubocop -a --cache false --no-parallel --format json > "$audit/safe.json" || test $? -eq 1
  git init -q --object-format=sha1 -b main
  git config core.hooksPath .git/local-hooks
  git config user.name Probe
  git config user.email fixture@example.invalid
  git config commit.gpgsign false
  git add .rubocop.yml lib
  git commit -qm start
  test "$(git rev-parse 'HEAD^{tree}')" = ec37ad9861b2d1080bf618978057e7048badf0f0
)

q=(bundle exec ruby -I"$root/lib" "$root/exe/queneau" "--lean=$checker"
   --sources=iseq,flow,guards -j "$jobs" "--assume=$laws")
for mode in all cop; do
  for run in plain details; do
    tag="$audit/$run-$mode"
    echo "$mode $run"
    cp -R "$audit/base" "$tag"
    (
      cd "$tag"
      initial=$(git rev-parse HEAD)
      if [[ "$run" == details ]]; then q+=(--explain); fi
      time "${q[@]}" --commit="$mode" > "$tag.out"
      time "${q[@]}" --verify="$mode" "$initial..HEAD" > "$tag.verify"
      if [[ "$run-$mode" == details-cop ]]; then
        "${q[@]}" --verify=all "$initial..HEAD" > "$tag.direct"
      fi
      test "$(git rev-parse 'HEAD^{tree}')" = 2d5c88fcc2e6521bb0b166b053e473e12af56cdb
    )
  done
  tag="$audit/details-$mode"
  for ext in out verify; do
    jq -c 'del(.explanation)' "$tag.$ext" > "$tag.stripped"
    cmp "$audit/plain-$mode.$ext" "$tag.stripped"
  done
  if [[ "$mode" == all ]]; then
    jq -c 'select(.event=="complete") | .explanation' "$tag.out" > "$tag.expected"
  else
    jq -sc 'map(select(.event=="step")) | reverse[] | .explanation' "$tag.out" > "$tag.expected"
  fi
  jq -c '.explanation' "$tag.verify" > "$tag.actual"
  test -s "$tag.expected"
  cmp "$tag.expected" "$tag.actual"
  echo "$mode verified"
done
jq -c '.explanation' "$audit/details-cop.direct" > "$audit/direct"
cmp "$audit/details-all.actual" "$audit/direct"
echo "Both modes verified the same final tree and explanation"
