/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Shared definitions for the formalization of Erdős Problem 18

* `ShortSums.SumDiv N R k`: `R` is a sum of at most `k` distinct divisors of `N`.
* `ShortSums.Realizes b E`: the finite set `E` of `k`-tuples is a "uniform tree" with exactly `b j`
  choices for the `j`-th coordinate after every initial segment occurring in `E`
  (the sets realizing `b` in the sense of Salo–Törmä). `ShortSums.HasShape P E` is the
  generalization in which the set of choices for the `j`-th coordinate satisfies `P j`.
* `ShortSums.wt K b = max 1 (b / K)`, the weight of a branching number.
* `ShortSums.tvExcess q c T`: the one-sided total variation distance between the law of
  `∑ i, c i • h i` (for `h` uniform on `∏ i, T i`) and the uniform distribution on `ZMod q`.
* `ShortSums.sumset q c E`: the set `{∑ i, c i • e i : e ∈ ∏ i, E i}` of `k`-tuples of residues.
* `ShortSums.avg S f`: the average of `f` over `S`.
* `ShortSums.primesIoc a b`: the primes in `(a, b]`.
-/

@[expose] public section

open Finset

namespace ShortSums

/-- `R` is a sum of at most `k` distinct positive divisors of `N`. -/
def SumDiv (N R k : ℕ) : Prop :=
  ∃ B : Finset ℕ, B ⊆ N.divisors ∧ ∑ b ∈ B, b = R ∧ B.card ≤ k

/-- The fibre of a set of `(k+1)`-tuples above a value `h` of the first coordinate, as a set of
`k`-tuples. -/
def fiber {k : ℕ} {α : Fin (k + 1) → Type} [∀ j, DecidableEq (α j)]
    (E : Finset ((j : Fin (k + 1)) → α j)) (h : α 0) : Finset ((j : Fin k) → α j.succ) :=
  (E.filter (fun x => x 0 = h)).image Fin.tail

/-- `Realizes b E`: `E` is nonempty and, for every `j`, every initial segment of length `j`
occurring in `E` has exactly `b j` continuations in its `j`-th coordinate. -/
def Realizes : {k : ℕ} → {α : Fin k → Type} → [∀ j, DecidableEq (α j)] →
    (Fin k → ℕ) → Finset ((j : Fin k) → α j) → Prop
  | 0, _, _, _, E => E.Nonempty
  | _ + 1, _, _, b, E => E.Nonempty ∧ (E.image (fun x => x 0)).card = b 0 ∧
      ∀ h ∈ E.image (fun x => x 0), Realizes (Fin.tail b) (fiber E h)

/-- `HasShape P E`: `E` is nonempty and, for every `j`, the set of `j`-th coordinates following
each initial segment of length `j` occurring in `E` satisfies `P j`. `Realizes b E` is the case
`P j T ↔ T.card = b j` (`Realizes.hasShape`). -/
def HasShape : {k : ℕ} → {α : Fin k → Type} → [∀ j, DecidableEq (α j)] →
    ((j : Fin k) → Finset (α j) → Prop) → Finset ((j : Fin k) → α j) → Prop
  | 0, _, _, _, E => E.Nonempty
  | _ + 1, _, _, P, E => E.Nonempty ∧ P 0 (E.image (fun x => x 0)) ∧
      ∀ h ∈ E.image (fun x => x 0), HasShape (fun j => P j.succ) (fiber E h)

/-- The weight `max 1 (b / K)` of a branching number `b`; its logarithm is `λ(b)` in the paper. -/
noncomputable def wt (K b : ℕ) : ℝ := max 1 ((b : ℝ) / K)

/-- One-sided total variation distance between the law of `∑ i, c i • h i`, with `h` uniform on
`∏ i, T i`, and the uniform distribution on `ZMod q`. -/
noncomputable def tvExcess (q : ℕ) [NeZero q] {s : ℕ} (c : Fin s → ℤ)
    (T : Fin s → Finset (ZMod q)) : ℝ :=
  ∑ v : ZMod q, max 0
    ((((Fintype.piFinset T).filter (fun h => ∑ i, c i • h i = v)).card : ℝ) /
      (∏ i, ((T i).card : ℝ)) - 1 / (q : ℝ))

/-- The sumset `{∑ i, c i • e i : e ∈ ∏ i, E i}` of `k`-tuples of residues. -/
def sumset {k s : ℕ} (q : Fin k → ℕ) (c : Fin s → ℤ)
    (E : Fin s → Finset ((j : Fin k) → ZMod (q j))) : Finset ((j : Fin k) → ZMod (q j)) :=
  (Fintype.piFinset E).image (fun e => ∑ i, c i • e i)

/-- Average of `f` over a finset. -/
noncomputable def avg {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ S, f i) / S.card

/-- Monotonicity of `avg`. -/
theorem avg_le_avg {ι : Type*} {S : Finset ι} {f g : ι → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

/-- `avg √f ≤ √(avg f)` (Cauchy–Schwarz). -/
theorem avg_sqrt_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    avg S (fun i => √(f i)) ≤ √(avg S f) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  unfold avg
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  calc (∑ i ∈ S, √(f i)) ^ 2 * S.card ≤ (S.card * ∑ i ∈ S, √(f i) ^ 2) * S.card := by
        gcongr; exact sq_sum_le_card_mul_sum_sq
    _ = (∑ i ∈ S, f i) * S.card ^ 2 := by
        rw [sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)]; ring

/-- The primes in the interval `(a, b]`. -/
def primesIoc (a b : ℕ) : Finset ℕ := (Finset.Ioc a b).filter Nat.Prime

end ShortSums
