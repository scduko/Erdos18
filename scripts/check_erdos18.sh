#!/bin/sh
# Run from the project root after fetching the Mathlib cache.
# This local check is independent of Palomar Comparator.
set -eu
for input in Erdos18.lean Solution.lean lake-manifest.json; do
  if [ ! -r "$input" ]; then
    echo "Cannot read $input. Run from the project root." >&2
    exit 2
  fi
done
lake build
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --stdin <<'LEAN'
import Solution

/-! Statement and axiom checks for the proof library. -/

open Filter Real

-- Theorem 1: the upper and lower bounds.
example : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, primorial n ∣ N →
    N ∣ n.factorial → ∀ R ≤ N, ShortSums.SumDiv N R ⌊C * Real.log n ^ 2⌋₊ :=
  ShortSums.sumDiv_of_primorial_dvd
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : ℕ,
    (∀ m, 1 ≤ m → m ≤ n.factorial → ShortSums.SumDiv n.factorial m h) →
      c * Real.log n ^ 2 ≤ h :=
  ShortSums.sumDiv_factorial_lower

-- Use the pinned statements for (a)–(c), and spell out the additional result.
example : type_of% Erdos18.erdos_18a := ShortSums.erdos_18a
example : type_of% Erdos18.erdos_18b := ShortSums.erdos_18b
example : type_of% Erdos18.erdos_18c := ShortSums.erdos_18c
example : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * log n ^ 2 ≤ (Erdos18.practicalH n.factorial : ℝ) ∧
      (Erdos18.practicalH n.factorial : ℝ) ≤ C * log n ^ 2 :=
  ShortSums.erdos_18_kominers

example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ N : ℕ, primorial n ∣ N → N ∣ n.factorial →
      Nat.IsPractical N ∧ (Erdos18.practicalH N : ℝ) ≤ C * Real.log n ^ 2 :=
  ShortSums.practicalH_of_primorial_dvd_all

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[``ShortSums.sumDiv_of_primorial_dvd,
             ``ShortSums.sumDiv_factorial_lower,
             ``ShortSums.practicalH_of_primorial_dvd_all,
             ``ShortSums.erdos_18_kominers,
             ``ShortSums.erdos_18a,
             ``ShortSums.erdos_18b,
             ``ShortSums.erdos_18c] do
    let deps ← collectAxioms n
    let forbidden := deps.filter fun ax => !(allowed.contains ax)
    unless forbidden.isEmpty do
      throwError "{n} uses forbidden axioms {forbidden}"
    logInfo m!"{n} uses {deps}"

-- Check all declarations from the project, including auxiliary lemmas.
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count : Nat := 0
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`Erdos18).isPrefixOf m || m == `Solution do continue
    let forbidden := (← collectAxioms n).filter fun ax => !(allowed.contains ax)
    unless forbidden.isEmpty do
      throwError "{n} ({m}) uses forbidden axioms {forbidden}"
    count := count + 1
  if count == 0 then
    throwError "No project declarations found"
  logInfo m!"{count} declarations of Erdos18 and Solution use only {allowed}"
LEAN
