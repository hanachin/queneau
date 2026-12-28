#!/usr/bin/env bash
# Rebuild the four fixed input sets. Run inside the extension gem environment.
# Only the replay of the extension specs and alias discovery use these gems.
set -euo pipefail
if [[ $# -ne 4 ]]; then
  echo "usage: bash fixed_inputs.sh CORE_JSON_DIR EXTENSION_JSON_DIR HISTORY_BASE NEW_OUTPUT" >&2
  exit 1
fi
tool=$(cd "$(dirname "$0")" && pwd)
core=$(cd "$1" && pwd)
extensions=$(cd "$2" && pwd)
base=$(cd "$3" && pwd)
mkdir "$4"
out=$(cd "$4" && pwd)
export BUNDLE_GEMFILE="$tool/../../Gemfile"

# These are the declarations used in the experiment, not Queneau defaults.
mkdir "$out"/{core,rails,rspec,stdlib}
{
  cat "$tool/spec-assumptions.txt"
  printf '%s\n' pure:baz non-false:baz non-nil:one/0/block 'pure:[]/1' 'truthy:[]/1' \
    array-index pure:arr literal-interpolation unobserved-forward-jumps
  cat "$tool"/{result,navigation,branch}-assumptions.txt
  printf '%s\n' pure:b pure:a pure:x pure:@b pure:updated_during pure:test pure:do_something pure:b/1
  cat "$tool/boolean-assumptions.txt"
  echo closed-captures
  for name in a bar local:bar '$gvar' const:CONST @@cvar @ivar @errors foo const:FOO::BAR const:::BAR array default; do
    echo "stable-read:$name"
  done
} > "$out/core/laws"
ruby -ractive_support/all "$tool/literal_aliases.rb" "$extensions"/rails-{prism,whitequark}.jsonl |
  jq -r 'select(.lookup=="same_definition") | "method-alias:"+.receiver+":"+(.names|sort|join(":"))' |
  LC_ALL=C sort -u > "$out/aliases"
test "$(wc -l < "$out/core/laws")" -eq 160
test "$(wc -l < "$out/aliases")" -eq 33
for group in core rails rspec; do
  cd "$out/$group"
  if [[ $group == core ]]; then
    printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n' > .rubocop.yml
    path=example.rb
    sources=("$core"/{,index-}parser_{prism,whitequark}.jsonl)
    runner=(bundle exec ruby)
  else
    printf 'plugins:\n  - rubocop-rspec\n  - rubocop-rails\nAllCops:\n  TargetRubyVersion: 4.1\n  TargetRailsVersion: 8.1\n  NewCops: enable\n' > .rubocop.yml
    path=app/models/example.rb
    if [[ $group == rspec ]]; then path=spec/example_spec.rb; fi
    sources=("$extensions/$group"-{prism,whitequark}.jsonl)
    runner=(ruby)
    cat "$out/core/laws" "$out/aliases" > laws
  fi
  "${runner[@]}" -r"$tool/assumptions" -e '
    $VERBOSE = nil
    audit = CopAudit::ModePairs.new(ARGV.shift)
    name = File.basename(Dir.pwd)
    gem = name == "core" ? "rubocop" : "rubocop-#{name}"
    File.write("source", Gem.loaded_specs.fetch(gem).full_name + "\n")
    audit.run(ARGV, $stdout)
  ' "$path" "${sources[@]}" > pairs.jsonl
  jq -c 'input_line_number as $i | . as $r |
    ("safe_mode","all_mode") as $m | select($r[$m]) |
    {id:($i-1), line:$m, cop:$r.cop, path:$r.path, versions:$r[$m]}' pairs.jsonl > inputs.jsonl
  wc -l "$PWD/inputs.jsonl"
done

cd "$base"
tree=$(git rev-parse 'HEAD^{tree}')
test "$tree" = ec37ad9861b2d1080bf618978057e7048badf0f0
test -z "$(git status --porcelain)"
printf 'mri-4.1.0-preview2@%s\n' "$tree" > "$out/stdlib/source"
cp "$tool/stdlib-assumptions.txt" "$out/stdlib/laws"
bundle exec ruby "$tool/initial_offenses.rb" > "$out/stdlib/inputs.jsonl"
wc -l "$out/stdlib/inputs.jsonl"

cd "$out"
ruby -rdigest -e '
  File.foreach(ARGV.fetch(0), chomp: true) do |line|
    expected, path = line.split("  ", 2)
    abort "different fixture: #{path}" unless Digest::SHA256.file(path).hexdigest == expected
  end
' "$tool/fixed_inputs.sha256"
