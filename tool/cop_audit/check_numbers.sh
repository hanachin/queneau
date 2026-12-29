#!/usr/bin/env bash
# Compare the exact initial pairs with direct output and both kinds of commits.
# All files and all Git objects stay in a new directory.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
inputs=$(realpath "${1:?usage: bash check_numbers.sh INPUT_DIR CHECKER OUTPUT_DIR}")
checker=$(realpath "${2:?missing checker}")
mkdir "${3:?missing output directory}"
out=$(cd "$3" && pwd)
cd "$out"
export BUNDLE_GEMFILE="$root/Gemfile"
export GIT_AUTHOR_DATE=2000-01-01T00:00:00Z GIT_COMMITTER_DATE=2000-01-01T00:00:00Z
grant=block-number:lib/open3.rb:pipeline_run:cmds.each_with_index:2:i
q=(bundle exec ruby "$root/exe/queneau" "--lean=$checker" --sources=iseq,flow,guards)
policy="--assume=numeric-predicates,$grant"
only=--only=Style/NumericPredicate

ruby -rjson -rdigest -rfileutils - "$inputs" <<'RUBY'
paths = {
  'lib/open3.rb' => 0, 'lib/pp.rb' => 0, 'lib/time.rb' => 5,
  'matrix-0.4.3/lib/matrix.rb' => 2, 'ostruct-0.6.3/lib/ostruct.rb' => 0,
  'bigdecimal-4.1.3/lib/bigdecimal.rb' => 7
}
expected = {}
%w[unsafe.jsonl discovery/input.jsonl validation/input.jsonl].each do |name|
  File.foreach(File.join(ARGV.first, name)) do |line|
    row = JSON.parse(line)
    path = row.fetch('path')
    next unless paths.key?(path) && row.fetch('id') == "#{path}:Style/NumericPredicate:#{paths[path]}"

    abort path if expected.key?(path) || row.fetch('safe') != false
    before, after = row.fetch('versions')
    abort path if before == after
    expected[path] = [before, after].map { |s| Digest::SHA256.hexdigest(s) }
    FileUtils.mkdir_p(File.dirname("base/#{path}"))
    File.binwrite("base/#{path}", before)
    File.binwrite('pp-correction', after) if path == 'lib/pp.rb'
  end
end
abort 'incomplete input' unless expected.keys.sort == paths.keys.sort
File.write('pairs.json', JSON.generate(expected))
RUBY

printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n' > base/.rubocop.yml
(
  cd base
  git init -q --object-format=sha1 -b main
  git config core.hooksPath .git/local-hooks
  git config user.name Fixture
  git config user.email fixture@example.invalid
  git config commit.gpgsign false
  git add -f -- .
  git -c maintenance.auto=false commit -qm distribution
)
start=$(git -C base rev-parse HEAD)

# The direct runs must produce exactly the five independently generated
# corrections. Ensure PP is untouched even though it uses the same name.
for jobs in 1 2; do
  for kind in plain details; do
    tag="$kind-$jobs"
    cp -R base "$tag"
    (
      cd "$tag"
      extra=()
      if [[ $kind == details ]]; then extra+=(--explain); fi
      time "${q[@]}" "-j$jobs" "$only" "$policy" "${extra[@]}" > "$out/$tag.out"
      ruby -rjson -rdigest -e '
        JSON.parse(File.read("../pairs.json")).each do |path, hashes|
          expected = hashes.fetch(path == "lib/pp.rb" ? 0 : 1)
          abort path unless Digest::SHA256.file(path).hexdigest == expected
        end'
      git add -u
      git write-tree > "$out/$tag.tree"
    )
    cmp plain-1.tree "$tag.tree"
    cmp plain-1.out <(jq -c 'del(.explanation)' "$tag.out")
  done
done
cmp details-1.out details-2.out
jq -Se 'select(.event=="step") | .explanation' details-1.out > selected
jq -e --arg grant "$grant" --slurpfile pairs pairs.json '
  length == 5 and (keys == ($pairs[0] | del(.["lib/pp.rb"]) | keys)) and
  all(to_entries[]; .key as $path | (.value | length) == 1 and
    (.value[0] | [.before,.after] == $pairs[0][$path] and .matched_by == "prism_numeric_predicates" and
      (.proof.sites | length) == 1 and
      (if $path == "lib/open3.rb" then
         .proof.assume == ["numeric-predicates",$grant] and .proof.sites[0].block_number.argument == 1
       else
         .proof.assume == ["numeric-predicates"] and .proof.sites[0].assigned_number.stores != null
       end)))' selected > /dev/null

reject() {
  local name=$1 file=$2 range=$3
  shift 3
  local code=0
  "${q[@]}" -j1 --explain "--verify=$mode" "$range" "$@" \
    > "$out/$mode-$name.out" 2> "$out/$mode-$name.err" || code=$?
  test "$code" = 2
  head -1 "$out/$mode-$name.err" | jq -e --arg file "$file" --arg mode "$mode" '
    .event == "verification_failed" and .mode == $mode and
    .explanation[$file][0].status == "held" and .explanation[$file][0].reason == "ISeq"' > /dev/null
}

for mode in cop all; do
  cp -R base "$mode"
  (
    cd "$mode"
    time "${q[@]}" -j2 --explain "$policy" "$only" "--commit=$mode" > "$out/$mode.out"
    test "$(git rev-list --count "$start..HEAD")" = 1
    test -z "$(git status --porcelain)"
    test "$(git rev-parse 'HEAD^{tree}')" = "$(cat "$out/plain-1.tree")"
    time "${q[@]}" -j1 --explain "$policy" "--verify=$mode" "$start..HEAD" > "$out/$mode.verify"
    event=step
    if [[ $mode == all ]]; then event=complete; fi
    cmp "$out/selected" <(jq -S --arg event "$event" 'select(.event==$event) | .explanation' "$out/$mode.out")
    cmp "$out/selected" <(jq -S .explanation "$out/$mode.verify")
    reject missing lib/open3.rb "$start..HEAD" --assume=numeric-predicates
    reject method lib/open3.rb "$start..HEAD" "${policy/pipeline_run/other}"
    reject path lib/open3.rb "$start..HEAD" "${policy/open3.rb/pp.rb}"
    # Verification stops at the first changed path when all grants are absent.
    reject none bigdecimal-4.1.3/lib/bigdecimal.rb "$start..HEAD"
    tip=$(
      export GIT_INDEX_FILE="$out/$mode.index"
      git read-tree HEAD
      blob=$(git hash-object -w "$out/pp-correction")
      git update-index --cacheinfo "100644,$blob,lib/pp.rb"
      git commit-tree "$(git write-tree)" -p HEAD -m 'Also change i in PP'
    )
    echo "$tip" > "$out/$mode.tip"
    reject sibling lib/pp.rb "$start..$tip" "$policy"
    "${q[@]}" -j1 --explain --assume=numeric-predicates,number:i \
      "--verify=$mode" "$start..$tip" > "$out/$mode-broad"
    jq -es 'any(.[]; .explanation["lib/pp.rb"][0].proof.assume == ["numeric-predicates","number:i"])' \
      "$out/$mode-broad" > /dev/null
  )
done
echo "Verified five exact pairs and rejected the PP correction at $(cat plain-1.tree)"

# Make the parent and endpoint questions distinct. The same five sites must
# still be present in the proof recomputed from the first and last blobs.
printf '%s\n' numeric-predicates "$grant" exception-construction string-concatenation > laws
bash "$root/tool/cop_audit/check_pristine.sh" "--numbers=$out/base" "$checker" "$out/mixed" 1 "$out/laws"
cmp selected <(jq -S 'select(.event=="step" and .cop=="Style/NumericPredicate") |
  .explanation' mixed/cop/create.jsonl)
jq -e --slurpfile selected selected '
  .all == "verified" and ([.counts[].steps] | add) == 4 and
  .explanation["lib/pp.rb"][0].matched_by == "prism_iseq" and
  .explanation as $final |
  all($selected[0] | to_entries[]; .key as $path |
    .value[0].before == $final[$path][0].before and
    .value[0].proof.sites == [$final[$path][0].proof.sites[] |
      select(.requires | index("numeric-predicates"))])' mixed/endpoints.json > /dev/null
