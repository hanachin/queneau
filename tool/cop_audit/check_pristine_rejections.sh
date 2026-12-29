#!/usr/bin/env bash
# Add three independent, deliberately wrong tips to a private clone. Each
# check must identify the changed file and the right pair of commits.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
original=$(realpath "${1:?usage: bash check_pristine_rejections.sh COP_HISTORY CHECKER OUTPUT}")
checker=$(realpath "${2:?missing checker}")
first=$(cat "$original/start")
test "$(git -C "$original/work" rev-parse "$first^{tree}")" = 5309fd7a9fe63e3551da637637ad7bb398fb1232
mkdir "${3:?missing output directory}"
dest=$(cd "$3" && pwd)
git clone -q --no-hardlinks --local "$original/work" "$dest/work"
export BUNDLE_GEMFILE="$root/Gemfile"
export GIT_AUTHOR_DATE=2000-01-01T00:00:00Z GIT_COMMITTER_DATE=2000-01-01T00:00:00Z
cd "$dest/work"
git config core.hooksPath .git/local-hooks
git config user.name Fixture
git config user.email fixture@example.invalid
git config commit.gpgsign false
tip=$(git rev-parse HEAD)
test "$(git rev-parse 'HEAD^{tree}')" = "$(cat "$original/tree")"
for file in optparse pp ipaddr; do
  (
    export GIT_INDEX_FILE="$dest/$file.index"
    git read-tree "$tip"
    blob=$(ruby -e '
      source = File.read(ARGV.fetch(0))
      from, to = case File.basename(ARGV[0], ".rb")
                 when "optparse" then ["val = rest\n", "val = eq\n"]
                 when "pp" then ["$VERBOSE = nil\n", "$VERBOSE = true\n"]
                 when "ipaddr" then ["a != 0 && a != 1\n", "a != 0 && a != 0\n"]
                 end
      abort "missing or ambiguous edit" unless source.scan(from).one?
      print source.sub(from, to)' "lib/$file.rb" | git hash-object -w --stdin)
    git update-index --cacheinfo "100644,$blob,lib/$file.rb"
    git commit-tree "$(git write-tree)" -p "$tip" -m "Change the result in $file"
  ) > "$dest/$file.tip"
  bad=$(cat "$dest/$file.tip")
  git diff --unified=0 "$tip" "$bad"
  for mode in cop all; do
    code=0
    report="$dest/$file.$mode"
    bundle exec ruby -I"$root/lib" "$root/exe/queneau" "--lean=$checker" --sources=iseq,flow,guards \
      -j1 --explain "--verify=$mode" "$first..$bad" > "$report.out" 2> "$report.err" || code=$?
    test "$code" = 2
    head -1 "$report.err" | jq -e --arg file "lib/$file.rb" --arg mode "$mode" --arg bad "$bad" \
      --arg original "$first" --arg tip "$tip" '
        .event == "verification_failed" and .mode == $mode and .commit == $bad and
        .base == (if $mode == "cop" then $tip else $original end) and (.explanation | keys) == [$file] and
        .explanation[$file][0].status == "held" and .explanation[$file][0].reason == "ISeq"' > /dev/null
  done
done
test -z "$(git status --porcelain)"
test "$(git rev-parse HEAD)" = "$tip"
echo "Both modes rejected all three tips"
