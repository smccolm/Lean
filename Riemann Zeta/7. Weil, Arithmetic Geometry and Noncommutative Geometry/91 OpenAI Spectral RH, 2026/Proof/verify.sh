#!/usr/bin/env bash
# Check the pinned standalone project from this directory.
set -euo pipefail
cd -- "$(dirname -- "$0")"
args=()
fresh=0
for arg in "$@"; do
  case "$arg" in
    --local) args=(--packages=local.json) ;;
    --fresh) fresh=1 ;;
    *) echo 'usage: bash verify.sh [--local] [--fresh]' >&2; exit 2 ;;
  esac
done
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-10}"
export LC_ALL=C
mkdir -p .lake
date -u
sha256sum --check --quiet SHA256SUMS
sha256sum --check --quiet LocalFiles.sha256
expected=.lake/expected.txt
sed -n 's|^[a-f0-9]*  \(OAI/.*\)\.lean$|\1|p' SHA256SUMS | tr / . | sort > "$expected"
test "$(wc -l < "$expected")" = 13810
find OAI -name '*.lean' -print | sed 's|\.lean$||;s|/|.|g' | sort > .lake/on-disk.txt
cmp "$expected" .lake/on-disk.txt
if grep -nRE --include='*.lean' '(^|[^[:alnum:]_])(sorry|admit|sorryAx|native_decide|implemented_by|unsafe|axiom)([^[:alnum:]_]|$)|^[[:space:]]*constant([[:space:]]+[^:[:space:]]|$)|set_option[[:space:]]+linter|nolint' OAI Audit.lean; then
  echo 'Proof integrity or linter policy violation.' >&2
  exit 1
else
  test "$?" = 1
fi
echo 'PASS source integrity and 13810-file manifest'
check_lean() {
  local out="$1"
  shift
  lake "${args[@]}" "$@" 2>&1 | tee "$out"
  if grep -Ei '(^|[[:space:]])(warning|error)(\([^)]*\))?:|declaration uses .sorry.|sorryAx|Try this:|^.*Found [1-9][0-9]* errors in' "$out"; then
    echo 'Lean diagnostics failed the verification gate.' >&2
    exit 1
  else
    test "$?" = 1
  fi
}
check_lean .lake/version.txt env lean --version
grep -q '^Lean (version 4\.34\.1,' .lake/version.txt
check_lean .lake/build.txt build
echo 'PASS Lake build'
check_lean .lake/audit.txt env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
grep -q '^Node 91: 13810 modules,' .lake/audit.txt
test "$(grep -c 'Verified direct proof dependency:' .lake/audit.txt)" = 29
test "$(grep -c 'depends on axioms:' .lake/audit.txt)" = 7
# Lean splits long axiom lists over several lines. Join just those records for comparison.
sed '/depends on axioms: / {
  :continued
  /\]$/! {
    N
    s/\n[[:space:]]*/ /
    b continued
  }
}' .lake/audit.txt > .lake/statements.txt
for thm in Riemann91.spectral \
    Riemann91.order_eq \
    Riemann91.riemann \
    OAI.NumberTheory.Langlands.HeckeLFunctions.riemannHypothesis_spectral \
    OAI.NumberTheory.Langlands.HeckeLFunctions.hecke_analytic \
    OAI.NumberTheory.Langlands.HeckeChar.Law.zeta_divisor \
    OAI.NumberTheory.Langlands.HeckeChar.mem_zeta_eigenspace; do
  grep -Fxq "'$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" .lake/statements.txt
done
grep -q '^-- Found 0 errors in [1-9].*in OAI with 15 linters' .lake/audit.txt
sort .lake/modules.txt > .lake/loaded.txt
cmp "$expected" .lake/loaded.txt
test "$(wc -l < .lake/axioms.tsv)" = "$(sed -n 's/^Node 91: 13810 modules, \([0-9]*\) constants,.*/\1/p' .lake/audit.txt)"
echo 'PASS spectral statements, direct dependencies, all constants, lint and import coverage'
if ((fresh)); then
  check_lean .lake/replay.txt env leanchecker --fresh --verbose OAI.Riemann91
  grep -Fq 'replaying OAI.Riemann91 with --fresh' .lake/replay.txt
  echo 'PASS fresh kernel replay'
fi
sha256sum --check --quiet SHA256SUMS
sha256sum --check --quiet LocalFiles.sha256
date -u
echo 'PASS node 91'
