#!/usr/bin/env bash
# Reproduce both numeric edits together with the ten return sites.
# Only the fixed MRI and Matrix sources are copied into disposable repos.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
fixture=$(realpath "${1:?usage: bash check_composed.sh FIXTURE CHECKER OUTPUT [JOBS]}")
checker=$(realpath "${2:?missing checker}")
mkdir "${3:?missing output directory}"
out=$(cd "$3" && pwd)
jobs=${4:-2}
for path in lib/time.rb matrix-0.4.3/lib/matrix.rb; do test -f "$fixture/$path"; done
echo numeric-predicates > "$out/laws"
bash "$root/tool/cop_audit/check_pristine.sh" "--methods=$fixture" "$checker" "$out/both" "$jobs" "$out/laws"
cd "$out"
start=$(cat both/cop/start)
tree=$(cat both/cop/tree)
jq -e '
  def tails: [.[] | select(.change == "unreachable-tail" and .requires == [])];
  .all == "verified" and (.explanation | length) == 2 and
  (.explanation["lib/time.rb"][0].proof.sites | tails | map(.record)) == [10] and
  (.explanation["matrix-0.4.3/lib/matrix.rb"][0].proof.sites | tails | map(.record)) ==
    [69,69,69,69,72,72,72,99,155] and
  all(.explanation[][]; .matched_by == "prism_composed" and
      .proof.assume == ["numeric-predicates"] and
      ([.proof.sites[] | select(.assigned_number)] | length) == 1)' \
  both/endpoints.json >/dev/null

export BUNDLE_GEMFILE="$root/Gemfile"
export GIT_AUTHOR_DATE=2000-01-01T00:00:00Z GIT_COMMITTER_DATE=2000-01-01T00:00:00Z
q=(bundle exec ruby -I"$root/lib" "$root/exe/queneau" "-j$jobs" "--lean=$checker" --sources=iseq,flow,guards)
law=--assume=numeric-predicates
for run in reverse plain; do
  cp -R both/base "$run"
  (
    cd "$run"
    git init -q --object-format=sha1 -b main
    git config core.hooksPath .git/local-hooks
    git config user.name Fixture
    git config user.email fixture@example.invalid
    git config commit.gpgsign false
    git add -f -- .
    git commit -qm distribution
    test "$(git rev-parse HEAD)" = "$start"
    if [[ $run == reverse ]]; then
      for cop in RedundantReturn NumericPredicate; do
        "${q[@]}" "$law" --explain --commit "--only=Style/$cop" > "$out/$cop.jsonl"
      done
      test "$(git rev-list --count "$start..HEAD")" = 2
      "${q[@]}" "$law" --explain --verify=cop "$start..HEAD" > "$out/parents.jsonl"
      jq -cSs 'map(select(.event=="step")) | reverse[] | .explanation' \
        "$out/RedundantReturn.jsonl" "$out/NumericPredicate.jsonl" > "$out/steps"
      jq -cS .explanation "$out/parents.jsonl" > "$out/replayed"
      cmp "$out/steps" "$out/replayed"
    else
      "${q[@]}" "$law" --commit=all --only=Style/NumericPredicate,Style/RedundantReturn > "$out/plain.jsonl"
      test "$(git rev-parse HEAD)" = "$(git -C "$out/both/all/work" rev-parse HEAD)"
      jq -cS 'del(.explanation)' "$out/both/all/create.jsonl" > "$out/stripped"
      jq -cS . "$out/plain.jsonl" > "$out/unexplained"
      cmp "$out/stripped" "$out/unexplained"
    fi
    test -z "$(git status --porcelain)"
    test "$(git rev-parse 'HEAD^{tree}')" = "$tree"
    "${q[@]}" "$law" --explain --verify=all "$start..HEAD" > "$out/$run.verify"
    jq -cS .explanation "$out/$run.verify" > "$out/$run.proof"
    cmp "$out/both/all/checked" "$out/$run.proof"
    code=0
    "${q[@]}" --explain --verify=all "$start..HEAD" > "$out/$run.out" 2> "$out/$run.err" || code=$?
    test "$code" = 2
    head -1 "$out/$run.err" | jq -e '.event == "verification_failed"' >/dev/null
  )
done
echo "Both orders and both explanation settings verified at $tree"
