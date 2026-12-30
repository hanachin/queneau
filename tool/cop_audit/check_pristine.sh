#!/usr/bin/env bash
# Use two independent copies of a distribution or an existing fixture.
# SAMPLE is an MRI source, --gems (three cops), --gems-all, the six-file
# fixture from check_numbers.sh (--numbers=DIR), --joined=MRI for the
# library and all 30 gems in a single project, the two-method fixtures
# (--methods=DIR or --methods-all=DIR), --moves=DIR or --moves-all=DIR
# for mixed assignments, --order=DIR or --order-all=DIR for GetoptLong,
# --timeout=DIR or --timeout-all=DIR for the local comparison in Timeout,
# --number-sites=DIR for the seven files with number: declarations,
# or --after-a=DIR for check_history.sh.
# A held combined verification exits 2 even when every parent passed.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
sample=${1:?usage: bash check_pristine.sh SAMPLE CHECKER OUTPUT [JOBS [ASSUMPTIONS_FILE]]}
checker=$(realpath "${2:?missing checker}")
mkdir "${3:?missing output directory}"
out=$(cd "$3" && pwd)
jobs=${4:-1}
only=()
author=Fixture
message=distribution
if [[ $sample == --gems || $sample == --gems-all || $sample == --joined=* ]]; then
  ruby "$root/tool/cop_audit/frame_gems.rb" "$out/base" > "$out/roots"
  if [[ $sample == --gems ]]; then
    expected=c490cd325784909475b44c0c40d3a578ec484ca5
    new_cops=enable
    only=(--only=Style/GuardClause,Style/ParallelAssignment,Style/RedundantReturn)
  elif [[ $sample == --joined=* ]]; then
    mkdir "$out/base/lib"
    cp "${sample#*=}"/lib/*.rb "$out/base/lib/"
    expected=d5164c6e6f1a054e0785b2d07f8af76add6c27dd
    new_cops=disable
  else
    expected=7f6c014bc38756c51963ceab5a6304a1c9e5e5a8
    new_cops=disable
  fi
elif [[ $sample == --timeout=* || $sample == --timeout-all=* ]]; then
  mkdir -p "$out/base/lib"
  cp "${sample#*=}/lib/timeout.rb" "$out/base/lib/"
  expected=c398a5061a446258dbb0d703811fbcee327265a3
  new_cops=disable
  if [[ $sample == --timeout=* ]]; then
    only=(--only=Style/NumericPredicate,Style/YodaCondition)
  fi
elif [[ $sample == --number-sites=* ]]; then
  files=${sample#*=}
  for path in lib/{ipaddr,resolv,shellwords,time}.rb bigdecimal-4.1.3/lib/bigdecimal{,/math}.rb \
      prime-0.1.4/lib/prime.rb; do
    mkdir -p "$out/base/$(dirname "$path")"
    cp "$files/$path" "$out/base/$path"
  done
  expected=e2bbca277580b2e35175c33573189c3c47f72b12
  new_cops=disable
elif [[ $sample == --after-a=* ]]; then
  mkdir "$out/base"
  git -C "${sample#--after-a=}" archive HEAD | tar -x -C "$out/base"
  expected=ec37ad9861b2d1080bf618978057e7048badf0f0
  new_cops=disable
  author=Probe
  message=start
elif [[ $sample == --numbers=* ]]; then
  mkdir "$out/base"
  git -C "${sample#--numbers=}" archive HEAD | tar -x -C "$out/base"
  expected=6ede2ca122bc638f1b93d804f16ebcda27b73dfe
  new_cops=disable
  only=(--only=Style/NumericPredicate,Style/RaiseArgs,Style/StringConcatenation,Style/StringLiterals)
elif [[ $sample == --order=* || $sample == --order-all=* ]]; then
  path=getoptlong-0.2.1/lib/getoptlong.rb
  mkdir -p "$out/base/$(dirname "$path")"
  cp "${sample#*=}/$path" "$out/base/$path"
  expected=8a260249b175b2c5be3275ab91f59b3e5edc26c3
  new_cops=disable
  if [[ $sample == --order=* ]]; then only=(--only=Style/YodaCondition,Style/NumericPredicate); fi
elif [[ $sample == --moves=* || $sample == --moves-all=* ]]; then
  files=${sample#*=}
  mkdir -p "$out/base/lib"
  selected=()
  for path in pp.rb optparse.rb; do
    if [[ -f $files/lib/$path ]]; then
      cp "$files/lib/$path" "$out/base/lib/$path"
      selected+=("$path")
    fi
  done
  case "${selected[*]}" in
    pp.rb) expected=ff2455d7de4658041e506b5cb0c3e14279d8587f
           only=(--only=Style/ParallelAssignment,Style/SpecialGlobalVars) ;;
    optparse.rb) expected=c8a9dbaf5714ddc9fc80c1295b0f4f60f74a5017
                 only=(--only=Style/NumericPredicate,Style/ParallelAssignment) ;;
    'pp.rb optparse.rb') expected=74920f15ea758796a167cdece842bcf9d29c47ef
                         only=(--only=Style/NumericPredicate,Style/ParallelAssignment,Style/SpecialGlobalVars) ;;
    *) echo 'missing pp.rb or optparse.rb' >&2; exit 1 ;;
  esac
  if [[ $sample == --moves-all=* ]]; then only=(); fi
  new_cops=disable
elif [[ $sample == --methods=* || $sample == --methods-all=* ]]; then
  files=${sample#*=}
  # Copy just the distributed sources. Verify the exact tree, including
  # the generated configuration, before asking RuboCop for any edits.
  selected=()
  for path in lib/time.rb matrix-0.4.3/lib/matrix.rb; do
    if [[ -f $files/$path ]]; then
      mkdir -p "$out/base/$(dirname "$path")"
      cp "$files/$path" "$out/base/$path"
      selected+=("${path##*/}")
    fi
  done
  case "${selected[*]}" in
    matrix.rb) expected=faf92745be863d673abbd9f2ffb39c08315b89bd ;;
    time.rb) expected=ac50bca11eb7cea538d6e611d42b9d41274485ce ;;
    'time.rb matrix.rb') expected=ec3389884defbe44423695cc751da368ac23384f ;;
    *) echo 'missing time.rb or matrix.rb' >&2; exit 1 ;;
  esac
  new_cops=disable
  if [[ $sample == --methods=* ]]; then
    only=(--only=Style/NumericPredicate,Style/RedundantReturn)
  fi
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
if [[ -n ${5:-} ]]; then
  declarations=$(realpath "$5")
  laws=$(paste -sd, "$declarations")
  q+=("--assume=$laws")
fi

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
    git config user.name "$author"
    git config user.email fixture@example.invalid
    git config commit.gpgsign false
    git add -f -- .
    git commit -qm "$message"
    test "$(git rev-parse 'HEAD^{tree}')" = "$expected"
    start=$(git rev-parse HEAD)
    echo "$start" > "$dest/start"
    code=0
    capture create "${only[@]}" "--commit=$mode" || code=$?
    if [[ $code != 0 ]]; then
      test "$code" = 2
      test "$(git rev-parse HEAD)" = "$start"
      test -z "$(git status --porcelain)"
      echo "$mode failed and left the original checkout intact" >&2
      if [[ $mode == all && -f $out/cop/held ]]; then
        # Recheck *all* paths, not just the first one in the CLI error.
        bundle exec ruby "$root/tool/cop_audit/declared_history.rb" \
          "$out" "$checker" "$declarations" > "$out/endpoints.json"
        jq -e '.all == "held"' "$out/endpoints.json" > /dev/null
      fi
      exit 2
    fi
    git rev-parse 'HEAD^{tree}' > "$dest/tree"
    capture verify "--verify=$mode" "$start..HEAD"
    if [[ $mode == cop ]]; then
      code=0
      capture direct --verify=all "$start..HEAD" || code=$?
      if [[ $code != 0 ]]; then
        # With assumptions, two individually supported comparisons can
        # still lack a joint proof. Always try the second history as well.
        if [[ $code != 2 || -z ${5:-} ]]; then exit "$code"; fi
        head -1 "$dest/direct.err" | jq -e '.event == "verification_failed"' > /dev/null
        touch "$dest/held"
      fi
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
test ! -f "$out/cop/held"
cmp "$out/cop/tree" "$out/all/tree"
jq -cS '.explanation' "$out/cop/direct.jsonl" > "$out/cop/ends"
jq -cS '.explanation' "$out/all/parents.jsonl" > "$out/all/ends"
cmp "$out/cop/ends" "$out/all/checked"
cmp "$out/all/ends" "$out/all/checked"
if [[ -n ${5:-} ]]; then
  bundle exec ruby "$root/tool/cop_audit/declared_history.rb" \
    "$out" "$checker" "$declarations" > "$out/endpoints.json"
  jq -e '.all == "verified"' "$out/endpoints.json" > /dev/null
fi
echo "Both histories verified at $(cat "$out/all/tree")"
