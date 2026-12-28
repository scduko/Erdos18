/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This challenge adapts Formal Conjectures at 064100a8918e62900d24066f9c66a6976d8366bb.
It brings together the definitions from AdditivelyComplete.lean, PracticalNumbers.lean and
ErdosProblems/18.lean, restates the three questions in ShortSums and adds Theorem 1.
-/
module

public import Mathlib

/-!
# Challenge: short sums of distinct divisors of factorials (Erdős Problem 18)

This file is the statement a reader should audit. It imports only Mathlib.

A positive integer `N` is *practical* if every `m ≤ N` is a sum of distinct divisors of `N`.
For practical `N`, Erdős defined `h(N)` as the least `h` such that every `1 ≤ m ≤ N` is a sum of
at most `h` distinct divisors of `N`. The three definitions below, `subsetSums`,
`Nat.IsPractical` and `Erdos18.practicalH`, are copied word for word from Formal Conjectures
(commit `064100a8918e62900d24066f9c66a6976d8366bb`), where `Erdos18.practicalH` formalizes
`h`. The Solution imports Formal Conjectures, so Comparator checks that these definitions
are identical, as kernel terms, to the ones in Formal Conjectures. For practical `N`,
`practicalH N` is exactly `h(N)`.

Erdős asked (Erdős Problem 18, [erdosproblems.com/18](https://www.erdosproblems.com/18)):
1. are there infinitely many practical `m` with `h(m) < (log log m)^{O(1)}`?
2. is `h(n!) < n^{o(1)}`?
3. is perhaps even `h(n!) < (log n)^{O(1)}`?

The first two theorems below are Theorem 1 of S. D. Kominers, *Short Sums of Distinct Divisors
of Factorials* (2026, hexagon 2612.05754v1): for `n ≥ 2` and `n# ∣ N ∣ n!`,
`h(N) ≪ (log n)²`; in particular `h(n!) ≍ (log n)²`. Here `n#` is the primorial, the product
of the primes `p ≤ n` (Mathlib's `primorial n`), and `log` is the natural logarithm. The lower
bound `h(n!) ≫ (log n)²` is the known counting bound, observed by Hughes and by Vinnor.

The last three theorems answer Erdős's three questions in the affirmative, in the exact form in
which Formal Conjectures states them (`Erdos18.erdos_18a`, `Erdos18.erdos_18b`,
`Erdos18.erdos_18c`). All three had been answered before the paper: (3) by Howe, Huffman,
Kohlmeyer and Kruer (`h(n!) ≪ (log n)⁹`, hexagon 2611.00748v1), (2) by Kohlmeyer and Kruer,
and (1) in the note *Sparse Divisor Sums* posted by Liam Price, with an explicit constant by
van Doorn and GPT-6 Astra Pro. Here they are derived from Theorem 1:
`h(n!) < (log n)³` for large `n` gives (3), and (2) and (1) follow from (3).

In all five theorems, "eventually" (`∀ᶠ n in atTop`) means "for all sufficiently large `n`",
and `∃ᶠ m in atTop` means "for infinitely many `m`".
-/

@[expose] public section

open Filter Real

variable {M : Type*} [AddCommMonoid M]

/-- The set of subset sums of a set `A ⊆ M`: the sums `∑ i ∈ B, i` over finite `B ⊆ A`. -/
def subsetSums (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

namespace Nat

/-- A natural number $n$ is *practical* if every positive integer $m ≤ n$ can be represented
as a sum of distinct divisors of $n$. -/
def IsPractical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → m ∈ subsetSums n.divisors

end Nat

namespace Erdos18

/-- For a practical number $n$, $h(n)$ is the maximum over all $1 ≤ m ≤ n$ of
the minimum number of divisors of $n$ needed to represent $m$ as a sum of
distinct divisors. -/
noncomputable def practicalH (n : ℕ) : ℕ :=
  Finset.sup (Finset.Icc 1 n) fun m =>
    sInf {k | ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card = k ∧ m ∈ subsetSums D}

end Erdos18

namespace ShortSums

/-- **Theorem 1 of the paper.** There is an absolute constant `C > 0` such that for every
`n ≥ 2` and every `N` with `n# ∣ N ∣ n!`, the number `N` is practical and
`h(N) ≤ C (log n)²`. -/
theorem practicalH_of_primorial_dvd_all :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ N : ℕ, primorial n ∣ N → N ∣ n.factorial →
      Nat.IsPractical N ∧ (Erdos18.practicalH N : ℝ) ≤ C * Real.log n ^ 2 := by
  sorry

/-- **Theorem 1, second assertion: `h(n!) ≍ (log n)²`.** There are constants `c > 0` and `C`
such that `c (log n)² ≤ h(n!) ≤ C (log n)²` for all sufficiently large `n`. -/
theorem erdos_18_kominers :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * log n ^ 2 ≤ (Erdos18.practicalH n.factorial : ℝ) ∧
        (Erdos18.practicalH n.factorial : ℝ) ≤ C * log n ^ 2 := by
  sorry

/-- **Erdős Problem 18, Conjecture 3 (`Erdos18.erdos_18c` in Formal Conjectures).** For some
`C > 0`, `h(n!) < (log n)^C` for all sufficiently large `n`. -/
theorem erdos_18c :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (Erdos18.practicalH n.factorial : ℝ) < (log n) ^ C := by
  sorry

/-- **Erdős Problem 18, Conjecture 2 (`Erdos18.erdos_18b` in Formal Conjectures).** For every
`ε > 0`, `h(n!) < n^ε` for all sufficiently large `n`. -/
theorem erdos_18b :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (Erdos18.practicalH n.factorial : ℝ) < (n : ℝ) ^ ε := by
  sorry

/-- **Erdős Problem 18, Conjecture 1 (`Erdos18.erdos_18a` in Formal Conjectures).** For some
`C > 0` there are infinitely many practical `m` with `h(m) < (log log m)^C`. -/
theorem erdos_18a :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ m in atTop, Nat.IsPractical m ∧
      (Erdos18.practicalH m : ℝ) < (log (log m)) ^ C := by
  sorry

end ShortSums
