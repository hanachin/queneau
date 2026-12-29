#!/usr/bin/env bash
# Test independent edits to returns or parallel assignments together
# with method contracts. Copy only fixed sources into disposable repos.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
fixture=${1:?usage: bash check_composed.sh FIXTURE|--moves=MRI CHECKER OUTPUT [JOBS]}
checker=$(realpath "${2:?missing checker}")
mkdir "${3:?missing output directory}"
out=$(cd "$3" && pwd)
jobs=${4:-2}
echo numeric-predicates > "$out/laws"
if [[ $fixture == --moves=* ]]; then
  mode=moves
  files=(lib/pp.rb lib/optparse.rb)
  cops=(NumericPredicate ParallelAssignment SpecialGlobalVars)
  echo 'global-alias:$>:$DEFAULT_OUTPUT' >> "$out/laws"
else
  mode=methods
  files=(lib/time.rb matrix-0.4.3/lib/matrix.rb)
  cops=(NumericPredicate RedundantReturn)
fi
fixture=$(realpath "${fixture#--moves=}")
for path in "${files[@]}"; do test -f "$fixture/$path"; done
bash "$root/tool/cop_audit/check_pristine.sh" "--$mode=$fixture" "$checker" "$out/both" "$jobs" "$out/laws"
cd "$out"
start=$(cat both/cop/start)
tree=$(cat both/cop/tree)
if [[ $mode == moves ]]; then
  jq -e '
    def edits($path): .explanation[$path][0].proof;
    def move: .sites[] | select(.change == "local-write" and .requires == []);
    .all == "verified" and (.explanation | length) == 2 and
    all(.explanation[][]; .matched_by == "prism_composed") and
    (edits("lib/pp.rb") | .assume == ["global-alias:$>:$DEFAULT_OUTPUT"] and
      (.sites | length) == 2 and ([move.producer] == ["putnil"])) and
    (edits("lib/optparse.rb") | .assume == ["numeric-predicates"] and (.sites | length) == 2 and
      ([move | [.producer, .parent, .readSlot, .slot, .nextWrite.record, .nextWrite.slot]] ==
       [["getlocal_WC_1",59,0,0,59,1]]))' both/endpoints.json >/dev/null
else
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
fi

export BUNDLE_GEMFILE="$root/Gemfile"
export GIT_AUTHOR_DATE=2000-01-01T00:00:00Z GIT_COMMITTER_DATE=2000-01-01T00:00:00Z
q=(bundle exec ruby -I"$root/lib" "$root/exe/queneau" "-j$jobs" "--lean=$checker" --sources=iseq,flow,guards)
# Compare every interval of this short history using just its two
# endpoints. This also checks that each parent retains its own proof.
bundle exec ruby "$root/tool/cop_audit/verify_intervals.rb" both "$checker" > intervals.jsonl
jq -es --argjson steps "${#cops[@]}" --slurpfile final both/endpoints.json '
  length == ($steps * ($steps + 1) / 2) and all(.[]; .event == "verified") and
  ([.[] | select(.first == 0 and .last == $steps) | .explanation] == [$final[0].explanation])
' intervals.jsonl >/dev/null
law="--assume=$(paste -sd, laws)"
only=$(IFS=,; echo "${cops[*]/#/Style/}")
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
      reverse=()
      for ((i=${#cops[@]}-1; i>=0; i--)); do
        cop=${cops[i]}
        "${q[@]}" "$law" --explain --commit "--only=Style/$cop" > "$out/$cop.jsonl"
        reverse+=("$out/$cop.jsonl")
      done
      test "$(git rev-list --count "$start..HEAD")" = "${#cops[@]}"
      "${q[@]}" "$law" --explain --verify=cop "$start..HEAD" > "$out/parents.jsonl"
      jq -cSs 'map(select(.event=="step")) | reverse[] | .explanation' \
        "${reverse[@]}" > "$out/steps"
      jq -cS .explanation "$out/parents.jsonl" > "$out/replayed"
      cmp "$out/steps" "$out/replayed"
    else
      "${q[@]}" "$law" --commit=all "--only=$only" > "$out/plain.jsonl"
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

# Keep the valid joint commit in the ancestry. A subsequent change to
# one operand must invalidate the endpoint proof for the affected path.
alter() {
  local tag=$1 path=$2 old=$3 new=$4
  cp -R both/all/work "$tag"
  (
    cd "$tag"
    ruby -e '
      file, old, replacement = ARGV
      src = File.binread(file)
      abort "ambiguous fixture" unless src.scan(old).one?
      File.binwrite(file, src.sub(old, replacement))
    ' "$path" "$old" "$new"
    git add -f -- "$path"
    git commit -qm "$tag"
    code=0
    "${q[@]}" "$law" --explain --verify=all "$start..HEAD" > "$out/$tag.out" 2> "$out/$tag.err" || code=$?
    test "$code" = 2
    head -1 "$out/$tag.err" | jq -e --arg p "$path" '
      .event == "verification_failed" and .explanation[$p][0].status == "held"' >/dev/null
  )
}
if [[ $mode == moves ]]; then
  alter old lib/pp.rb 'verbose = $VERBOSE' 'verbose = $DEBUG'
  alter nil lib/pp.rb '$VERBOSE = nil' '$VERBOSE = false'
  alter alias lib/pp.rb 'out=$DEFAULT_OUTPUT' 'out=$stderr'
  alter read lib/optparse.rb 'val = rest' 'val = opt'
  alter local lib/optparse.rb 'has_arg = eq' 'opt = eq'
  alter write lib/optparse.rb 'val = rest' 'opt = rest'
  alter arity lib/optparse.rb '(arity = cb.arity).negative?' '(arity = cb.arity).positive?'
  for path in "${files[@]}"; do
    missing=numeric-predicates
    if [[ $path == lib/optparse.rb ]]; then missing='global-alias:$>:$DEFAULT_OUTPUT'; fi
    code=0
    (cd both/all/work && "${q[@]}" "--assume=$missing" --explain --verify=all "$start..HEAD") \
      > "without-${path##*/}.out" 2> "without-${path##*/}.err" || code=$?
    test "$code" = 2
    head -1 "without-${path##*/}.err" | jq -e --arg p "$path" '
      .event == "verification_failed" and .explanation[$p][0].status == "held" and
      ([.explanation[][] | select(.status == "held")] | length) == 1' >/dev/null
  done
else
  matrix=matrix-0.4.3/lib/matrix.rb
  alter offset lib/time.rb '[year, mon, day, hour, min, sec]' '[year, day, mon, hour, min, sec]'
  alter digits lib/time.rb 'fraction_digits.positive?' 'fraction_digits.negative?'
  alter diagonal "$matrix" 'return Matrix.empty if size.zero?' 'return Matrix.empty if size.positive?'
  alter column "$matrix" 'r.column(0)' 'r.column(1)'
  alter scalar "$matrix" '[Scalar.new(other), self]' '[self, Scalar.new(other)]'
  alter vector "$matrix" '[Matrix::Scalar.new(other), self]' '[self, Matrix::Scalar.new(other)]'
fi
echo "Both orders and both explanation settings verified at $tree"
