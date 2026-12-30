#!/usr/bin/env bash
# Build HEAD and exercise the installed executable outside the source tree.
# Dependencies (including RBS and TypeProf) must already be available to RubyGems.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
dir=$(mktemp -d)
echo "Package audit in $dir"
mkdir "$dir/src" "$dir/repo" "$dir/repo/sig"
umask 0022
git -c tar.umask=0022 archive HEAD | tar -xf - -C "$dir/src"
(
  cd "$dir/src"
  BUNDLE_GEMFILE="$PWD/Gemfile" bundle exec ruby -r./tool/cop_audit/mixed_evidence - "$dir" <<'RUBY'
dir = ARGV.fetch(0)
text, calls, signature = CopAudit::MixedEvidence::CASES.fetch(:mixed)
File.write("#{dir}/repo/.rubocop.yml", "AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n")
File.write("#{dir}/repo/session.rb", text)
File.write("#{dir}/repo/calls.rb", calls)
File.write("#{dir}/repo/sig/session.rbs", signature)
File.write("#{dir}/original", text)
File.write("#{dir}/full", text.gsub('&.', '.'))
prefix = CopAudit::MixedFiles::SESSION + CopAudit::MixedFiles::DIRECTORY
File.write("#{dir}/partial", prefix + text.delete_prefix(prefix).gsub('&.', '.'))
RUBY
)
unset BUNDLE_GEMFILE BUNDLE_FROZEN RUBYLIB RUBYOPT
cd "$dir/src"
gem build queneau.gemspec --output "$dir/queneau.gem"
gem install --local --ignore-dependencies --no-document --install-dir "$dir/gems" "$dir/queneau.gem"
export GEM_PATH="$dir/gems:$(gem env path)"
export XDG_CACHE_HOME="${XDG_CACHE_HOME:-$dir/cache}"
cd "$dir/repo"
ruby -rrubygems/package -rqueneau - "$dir" <<'RUBY'
dir = ARGV.fetch(0)
artifact = Gem::Package.new("#{dir}/queneau.gem")
artifact.verify
spec = artifact.spec
root = Gem.loaded_specs.fetch('queneau').gem_dir
abort 'wrong installation' unless root == "#{dir}/gems/gems/#{spec.full_name}"
spec.files.each do |path|
  abort "different contents: #{path}" unless File.binread("#{dir}/src/#{path}") == File.binread("#{root}/#{path}")
end
files = Queneau::Lean::Build::FILES.map { |f| "tool/flow_check/#{f}" }
abort 'missing Lean files' unless (files - spec.files).empty?
puts "#{spec.full_name}, #{spec.files.size} files, #{files.size} checker inputs"
RUBY

init_repo() {
  git init -q --object-format=sha1 -b main
  git config core.hooksPath .git/local-hooks
  git config user.name Probe
  git config user.email fixture@example.invalid
  git config commit.gpgsign false
}

init_repo
git add .rubocop.yml session.rb calls.rb sig/session.rbs
git commit -qm start
start=$(git rev-parse HEAD)

q=("$dir/gems/bin/queneau" --lean --sources=iseq,flow,guards --explain)
nav=Lint/RedundantSafeNavigation
grants=('--trust=rbs:Session#lookup/1/block:non-nil' '--trust=typeprof:Directory#find/0/kw/key:non-nil')
"${q[@]}" -j1 --only="$nav" --stdin session.rb < session.rb > "$dir/local.rb" 2> "$dir/local.log"
cmp "$dir/partial" "$dir/local.rb"
"${q[@]}" "${grants[@]}" -j1 --only="$nav" --stdin session.rb < session.rb > "$dir/typed.rb" 2> "$dir/typed.log"
cmp "$dir/full" "$dir/typed.rb"
cmp "$dir/original" session.rb

both="--only=$nav,Style/StringLiterals"
"${q[@]}" "${grants[@]}" -j1 "$both" --commit=all --branch single > "$dir/all"
test "$(git rev-parse HEAD)" = "$start"
test "$(git rev-list --count "$start..single")" = 1
"${q[@]}" "${grants[@]}" -j2 "$both" --commit=cop > "$dir/cop"
test "$(git rev-list --count "$start..HEAD")" = 2
git diff --exit-code single HEAD --
test -z "$(git status --porcelain)"

# A dirty worktree must neither override nor supply evidence for a history.
printf '\nDirectory.new.label(nil)\n' >> calls.rb
ruby -pi -e 'sub(/-> User$/, "-> User?")' sig/session.rbs
"${q[@]}" "${grants[@]}" -j1 --verify=cop "$start..HEAD" > "$dir/cop.verify"
"${q[@]}" "${grants[@]}" -j2 --verify=all "$start..single" > "$dir/all.verify"
"${q[@]}" "${grants[@]}" -j1 --verify=all "$start..HEAD" > "$dir/direct"
jq -sc 'map(select(.event=="step"))|reverse[]|.explanation' "$dir/cop" > "$dir/steps"
jq -c 'select(.event=="complete")|.explanation' "$dir/all" > "$dir/endpoints"
jq -e '.["session.rb"] | any(.proof.internal==[12,14] and
       [.proof.conditions[].site.record]==[9,11])' "$dir/endpoints" > /dev/null
cmp "$dir/steps" <(jq -c '.explanation' "$dir/cop.verify")
cmp "$dir/endpoints" <(jq -c '.explanation' "$dir/all.verify")
cmp "$dir/endpoints" <(jq -c '.explanation' "$dir/direct")
if "${q[@]}" "${grants[0]}" -j1 --verify=all "$start..HEAD" > "$dir/missing" 2>&1; then
  echo 'Unexpectedly accepted missing grant' >&2
  exit 1
else
  test "$?" = 2
fi
grep -q 'verification failed' "$dir/missing"
echo "Installed executable verified both histories at $(git rev-parse 'HEAD^{tree}')"

# The installed checker also needs the frame and branch proofs. Use a
# fresh history so the type test's deliberately modified files cannot
# participate in this check.
mkdir "$dir/frames"
cp .rubocop.yml "$dir/frames/"
cd "$dir/frames"
init_repo
cat > frames.rb <<'RUBY'
def copy(x, y)
  value = nil
  2.times do
    local, value = x, y
    observe(local, value)
  end
  return value
end

def choose(flag, left)
  if flag
    return left
  else
    return nil
  end
end

def protected_return
  return true
rescue Interrupt
  :caught
end
RUBY
git add .rubocop.yml frames.rb
git commit -qm original
start=$(git rev-parse HEAD)
only=--only=Style/GuardClause,Style/ParallelAssignment,Style/RedundantReturn
"${q[@]}" -j1 "$only" --stdin frames.rb < frames.rb > "$dir/frames-selected" 2> "$dir/frames-stdin.log"
"${q[@]}" -j2 "$only" --commit=all > "$dir/frames-all"
cmp "$dir/frames-selected" frames.rb
grep -q 'local = x' frames.rb
grep -q 'return true' frames.rb
grep -q 'return left if flag' frames.rb
test "$(git rev-list --count "$start..HEAD")" = 1
test -z "$(git status --porcelain)"
"${q[@]}" -j1 --verify=all "$start..HEAD" > "$dir/frames-verify"
jq -c 'select(.event=="complete")|.explanation' "$dir/frames-all" > "$dir/frames-ends"
cmp "$dir/frames-ends" <(jq -c '.explanation' "$dir/frames-verify")
jq -e '.["frames.rb"][0].proof | .kind == "internal" and .source == "guards" and
       (.paths | any(.producer == "getlocal_WC_1" and .parent == .nextWrite.record)) and
       ([.paths[] | select(.change == "unreachable-tail")] | length >= 2)' "$dir/frames-ends" > /dev/null
echo "Installed executable verified the composed frame edits at $(git rev-parse 'HEAD^{tree}')"

# Use the same packaged binary for a derived and an explicitly scoped fact.
mkdir "$dir/numbers"
cp .rubocop.yml "$dir/numbers/"
cd "$dir/numbers"
init_repo
cat > counts.rb <<'RUBY'
def empty(xs)
  n = xs.length
  n == 0
end

def run(xs)
  xs.visit { |x, i| i == 0 }
end

def other(xs)
  xs.visit { |x, i| i == 0 }
end
RUBY
git add .rubocop.yml counts.rb
git commit -qm original
grant=block-number:counts.rb:run:xs.visit:2:i
permit="--assume=numeric-predicates,$grant"
"${q[@]}" -j2 "$permit" --only=Style/NumericPredicate --commit=all > "$dir/numbers-all"
test "$(grep -c 'i == 0' counts.rb)" = 1
test "$(grep -c 'i.zero?' counts.rb)" = 1
grep -q 'n.zero?' counts.rb
"${q[@]}" -j1 "$permit" --verify=all HEAD^..HEAD > "$dir/numbers-verify"
jq -c 'select(.event=="complete")|.explanation' "$dir/numbers-all" > "$dir/numbers-ends"
cmp "$dir/numbers-ends" <(jq -c '.explanation' "$dir/numbers-verify")
jq -e --arg grant "$grant" '.["counts.rb"][0].proof | .assume == ["numeric-predicates",$grant] and
  (.sites | length == 2 and any(.assigned_number.stores[0].subject == "length") and
    any(.block_number.method == "run" and .block_number.argument == 1))' "$dir/numbers-ends" > /dev/null
code=0
"${q[@]}" -j1 --assume=numeric-predicates --verify=all HEAD^..HEAD > "$dir/numbers-missing" 2>&1 || code=$?
test "$code" = 2
grep -q 'verification failed' "$dir/numbers-missing"
echo "Installed executable verified the two numeric sites at $(git rev-parse 'HEAD^{tree}')"

# Reuse the installed checker and keep both sites in the same file.
mkdir "$dir/methods"
cp .rubocop.yml "$dir/methods/"
cd "$dir/methods"
init_repo
cat > methods.rb <<'RUBY'
def split(a, b)
  a, b = b.divmod(a)
  return a, b
end

def empty(xs)
  n = xs.length
  n == 0
end
RUBY
git add .rubocop.yml methods.rb
git commit -qm methods
only=--only=Style/NumericPredicate,Style/RedundantReturn
"${q[@]}" -j2 --assume=numeric-predicates "$only" --commit=all > "$dir/methods-all"
test "$(git diff --name-only HEAD^ HEAD)" = methods.rb
grep -Fq '[a, b]' methods.rb
grep -Fq 'n.zero?' methods.rb
test -z "$(git status --porcelain)"
"${q[@]}" -j1 --assume=numeric-predicates --verify=all HEAD^..HEAD > "$dir/methods-verify"
jq -c 'select(.event=="complete")|.explanation' "$dir/methods-all" > "$dir/methods-ends"
cmp "$dir/methods-ends" <(jq -c '.explanation' "$dir/methods-verify")
jq -e '.["methods.rb"][0] | .matched_by == "prism_composed" and
  .proof.assume == ["numeric-predicates"] and
  (.proof.sites | length == 2 and .[0].change == "unreachable-tail" and
    .[0].requires == [] and .[1].assigned_number.stores[0].subject == "length")' "$dir/methods-ends" > /dev/null
code=0
"${q[@]}" -j1 --verify=all HEAD^..HEAD > "$dir/methods-missing" 2>&1 || code=$?
test "$code" = 2
grep -q 'verification failed' "$dir/methods-missing"
echo "Installed executable verified the two methods at $(git rev-parse 'HEAD^{tree}')"

# A branch projection in another method cannot grant a numeric fact.
cat > methods.rb <<'RUBY'
def safe(x)
  x.run if x
end

def empty(xs)
  n = xs.length
  n == 0
end
RUBY
git add methods.rb
git commit -qm branches
permit=--assume=numeric-predicates,non-false:local:x,unobserved-branch-polls
only=--only=Style/NumericPredicate,Style/SafeNavigation
"${q[@]}" -j2 "$permit" "$only" --commit=all > "$dir/branches-all"
grep -Fq 'x&.run' methods.rb
grep -Fq 'n.zero?' methods.rb
test -z "$(git status --porcelain)"
"${q[@]}" -j1 "$permit" --verify=all HEAD^..HEAD > "$dir/branches-verify"
jq -c 'select(.event=="complete")|.explanation' "$dir/branches-all" > "$dir/branches-ends"
cmp "$dir/branches-ends" <(jq -c '.explanation' "$dir/branches-verify")
jq -e '.["methods.rb"][0] | .matched_by == "prism_combined" and
  .proof.assume == ["numeric-predicates","non-false:local:x","unobserved-branch-polls"] and
  (.proof.sites |
    any(.record == 1 and .branch_polls.quiet_before == [2] and .branch_polls.quiet_after == [3]) and
    any(.record == 2 and .assigned_number.stores[0].subject == "length") and
    all(.record != 2 or (.branch_polls == null and .omitted != "poll")))' "$dir/branches-ends" > /dev/null
code=0
"${q[@]}" -j1 --assume=numeric-predicates,non-false:local:x --verify=all HEAD^..HEAD > "$dir/branches-missing" 2>&1 || code=$?
test "$code" = 2
grep -q 'verification failed' "$dir/branches-missing"
echo "Installed executable verified the projected and fully observed methods at $(git rev-parse 'HEAD^{tree}')"

# Both loads are structural. The other two methods have just their own
# declarations. Neither a parent commit nor a grant for n is available.
mkdir "$dir/moves"
cp .rubocop.yml "$dir/moves/"
cd "$dir/moves"
init_repo
cat > moves.rb <<'RUBY'
require 'English'

verbose, $VERBOSE = $VERBOSE, nil
$VERBOSE = verbose

def output(out = $>)
  out
end

def copy(eq, rest)
  val = nil
  2.times do
    has_arg, val = eq, rest
    observe(has_arg, val)
  end
  val
end

def empty(xs)
  n = xs.length
  n == 0
end
RUBY
git add .rubocop.yml moves.rb
git commit -qm original
start=$(git rev-parse HEAD)
only=--only=Style/NumericPredicate,Style/ParallelAssignment,Style/SpecialGlobalVars
permit='--assume=numeric-predicates,global-alias:$>:$DEFAULT_OUTPUT'
"${q[@]}" -j2 "$permit" "$only" --commit=all > "$dir/moves-all"
test "$(git rev-parse HEAD^)" = "$start"
test -z "$(git status --porcelain)"
"${q[@]}" -j1 "$permit" --verify=all "$start..HEAD" > "$dir/moves-verify"
jq -cS 'select(.event=="complete") | .explanation' "$dir/moves-all" > "$dir/moves-ends"
cmp "$dir/moves-ends" <(jq -cS .explanation "$dir/moves-verify")
jq -e '.["moves.rb"][0] | .matched_by == "prism_composed" and
  .proof.assume == ["numeric-predicates","global-alias:$>:$DEFAULT_OUTPUT"] and
  (.proof.sites | length == 4 and
    any(.assigned_number.stores[0].subject == "length") and
    any(.requires == ["global-alias:$>:$DEFAULT_OUTPUT"]) and
    any(.producer == "putnil" and .requires == []) and
    any(.producer == "getlocal_WC_1" and .parent == .nextWrite.record and .requires == []))' \
  "$dir/moves-ends" > /dev/null
echo "Installed executable verified both assignments and both contracts at $(git rev-parse 'HEAD^{tree}')"

# The original and final instructions suffice without a comparison
# commit in between. Recheck each permission on the installed binary.
mkdir "$dir/order"
cp .rubocop.yml "$dir/order/"
cd "$dir/order"
init_repo
cat > length.rb <<'RUBY'
def given?(arguments)
  0 < arguments.length
end
RUBY
git add .rubocop.yml length.rb
git commit -qm original
start=$(git rev-parse HEAD)
only=--only=Style/YodaCondition,Style/NumericPredicate
permit=--assume=numeric-predicates,integer-order:length
"${q[@]}" -j2 "$permit" "$only" --commit=all > "$dir/order-all"
test "$(git rev-parse HEAD^)" = "$start"
test -z "$(git status --porcelain)"
grep -Fxq '  arguments.length.positive?' length.rb
"${q[@]}" -j1 "$permit" --verify=all "$start..HEAD" > "$dir/order-verify"
jq -cS 'select(.event=="complete") | .explanation' "$dir/order-all" > "$dir/order-ends"
cmp "$dir/order-ends" <(jq -cS .explanation "$dir/order-verify")
jq -e '.["length.rb"][0] | .matched_by == "prism_combined" and
  .proof.assume == ["numeric-predicates","integer-order:length"] and
  (.proof.sites | length == 1 and .[0].subject == "length" and
    (.[0].order_test | [.comparison,.intermediate,.literal,.predicate] == ["<",">",0,"positive?"]))' \
  "$dir/order-ends" > /dev/null
for term in numeric-predicates integer-order:length; do
  code=0
  "${q[@]}" -j1 "--assume=$term" --verify=all "$start..HEAD" > "$dir/order-missing" 2>&1 || code=$?
  test "$code" = 2
  grep -q 'verification failed' "$dir/order-missing"
done
echo "Installed executable verified the two rules at one comparison at $(git rev-parse 'HEAD^{tree}')"

# A local order proof needs precisely the read in the original comparison.
# Neither a declaration about this name as a number nor an intermediate
# commit is supplied to the installed executable.
mkdir "$dir/local-order"
cp .rubocop.yml "$dir/local-order/"
cd "$dir/local-order"
init_repo
cat > sign.rb <<'RUBY'
def invalid?(sec)
  0 > sec
end
RUBY
git add .rubocop.yml sign.rb
git commit -qm original
start=$(git rev-parse HEAD)
permit=--assume=numeric-predicates,integer-order:sec
"${q[@]}" -j2 "$permit" "$only" --commit=all > "$dir/local-all"
test "$(git rev-parse HEAD^)" = "$start"
test -z "$(git status --porcelain)"
grep -Fxq '  sec.negative?' sign.rb
"${q[@]}" -j1 "$permit" --verify=all "$start..HEAD" > "$dir/local-verify"
jq -cS 'select(.event=="complete") | .explanation' "$dir/local-all" > "$dir/local-ends"
cmp "$dir/local-ends" <(jq -cS .explanation "$dir/local-verify")
jq -e '.["sign.rb"][0] | .matched_by == "prism_numeric_predicates" and
  .proof.assume == ["numeric-predicates","integer-order:sec"] and
  (.proof.sites | length == 1 and .[0].subject == "sec" and
    .[0].requires == ["numeric-predicates","integer-order:sec"] and
    .[0].numeric_source.slot == 0 and .[0].numeric_source.reversed and
    (.[0].order_test | [.comparison,.intermediate,.literal,.predicate,.producer_pc] ==
                      [">","<",0,"negative?",[1,0]]))' "$dir/local-ends" > /dev/null
for term in numeric-predicates integer-order:sec numeric-predicates,integer-order:other; do
  code=0
  "${q[@]}" -j1 "--assume=$term" --verify=all "$start..HEAD" > "$dir/local-missing" 2>&1 || code=$?
  test "$code" = 2
  grep -q 'verification failed' "$dir/local-missing"
done
echo "Installed executable verified local ordering at $(git rev-parse 'HEAD^{tree}')"

# Two copies share a source hash and basename. Only one remainder
# is covered. Neither a direct nor a stored size has a numeric grant.
mkdir -p "$dir/file-number/lib" "$dir/file-number/other"
cp .rubocop.yml "$dir/file-number/"
cd "$dir/file-number"
init_repo
cat > lib/prime.rb <<'RUBY'
def divisible?(n)
  n % 7 == 0
end

def empty_count?(xs)
  xs.size == 0
end

def stored_count?(xs)
  n = xs.size
  n == 0
end
RUBY
cp lib/prime.rb other/prime.rb
git add .rubocop.yml lib/prime.rb other/prime.rb
git commit -qm original
start=$(git rev-parse HEAD)
permit=--assume=file-number:lib/prime.rb:%
"${q[@]}" -j2 "$permit" --only=Style/NumericPredicate --commit=all > "$dir/file-all"
test "$(git rev-parse HEAD^)" = "$start"
test "$(git diff --name-only "$start" HEAD)" = lib/prime.rb
test -z "$(git status --porcelain)"
cmp lib/prime.rb <(sed 's/n % 7 == 0/(n % 7).zero?/' other/prime.rb)
for file in lib/prime.rb other/prime.rb; do
  "$dir/gems/bin/queneau" "$permit" --only=Style/NumericPredicate --stdin "$file" \
    < other/prime.rb > "$dir/file-stdin" 2> "$dir/file-stdin.log"
  cmp "$file" "$dir/file-stdin"
done
"${q[@]}" -j1 "$permit" --verify=all "$start..HEAD" > "$dir/file-verify"
jq -cS 'select(.event=="complete")|.explanation' "$dir/file-all" > "$dir/file-ends"
cmp "$dir/file-ends" <(jq -cS .explanation "$dir/file-verify")
jq -e '.["lib/prime.rb"][0].proof |
  .assume == ["file-number:lib/prime.rb:%"] and
  (.sites|length)==1 and .sites[0].requires == .assume' "$dir/file-ends" > /dev/null
code=0
"${q[@]}" -j2 --assume=numeric-predicates,file-number:other/prime.rb:% \
  --verify=all "$start..HEAD" > "$dir/file-out" 2> "$dir/file-err" || code=$?
test "$code" = 2
test ! -s "$dir/file-out"
head -1 "$dir/file-err" | jq -e '.event=="verification_failed" and
  .explanation["lib/prime.rb"][0].reason=="ISeq"' > /dev/null
echo "Installed executable verified the named file at $(git rev-parse 'HEAD^{tree}')"
