/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Defs

/-!
# Elementary manipulations of sums of distinct divisors
-/

@[expose] public section

open Finset

namespace ShortSums

/-- `SumDiv` is monotone in the number of summands. -/
theorem SumDiv.mono {N R k k' : ℕ} (h : SumDiv N R k) (hk : k ≤ k') : SumDiv N R k' := by
  obtain ⟨B, hB, hs, hc⟩ := h
  exact ⟨B, hB, hs, hc.trans hk⟩

/-- A sum of distinct divisors of `N` is also a sum of distinct divisors of any nonzero multiple
of `N`. -/
theorem SumDiv.of_dvd {N N' R k : ℕ} (h : SumDiv N R k) (hN : N ∣ N') (hN' : N' ≠ 0) :
    SumDiv N' R k := by
  obtain ⟨B, hB, hs, hc⟩ := h
  exact ⟨B, hB.trans (Nat.divisors_subset_of_dvd hN' hN), hs, hc⟩

/-- `0` is the empty sum. -/
theorem sumDiv_zero (N k : ℕ) : SumDiv N 0 k := ⟨∅, by simp, by simp, by simp⟩

/-- **The reduction step.** If `Z` is a set of divisors of `A`, none divisible by `M ∣ A`, with
`∑ Z ≡ y [MOD M]` and `∑ Z ≤ y`, then a representation of `(y - ∑ Z) / M` by divisors of `A / M`
gives one of `y` by divisors of `A`. -/
theorem SumDiv.reduce {A M y k : ℕ} (hA : A ≠ 0) (hMA : M ∣ A) (Z : Finset ℕ)
    (hZ : ∀ z ∈ Z, z ∣ A ∧ ¬ M ∣ z) (hmod : (∑ z ∈ Z, z) ≡ y [MOD M]) (hle : ∑ z ∈ Z, z ≤ y)
    (hrest : SumDiv (A / M) ((y - ∑ z ∈ Z, z) / M) k) : SumDiv A y (Z.card + k) := by
  obtain ⟨B', hB'sub, hB'sum, hB'card⟩ := hrest
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact hA (zero_dvd_iff.1 hMA)
  have hMdvd : M ∣ y - ∑ z ∈ Z, z := (Nat.modEq_iff_dvd' hle).1 hmod
  have hinj : Set.InjOn (fun b => M * b) (B' : Set ℕ) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hM0) h
  have hdisj : Disjoint Z (B'.image (fun b => M * b)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hz'
    exact (hZ _ hz).2 (dvd_mul_right M b)
  refine ⟨Z ∪ B'.image (fun b => M * b), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Nat.mem_divisors.2 ⟨(hZ x hx).1, hA⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      have hbd : b ∣ A / M := Nat.dvd_of_mem_divisors (hB'sub hb)
      refine Nat.mem_divisors.2 ⟨?_, hA⟩
      calc M * b ∣ M * (A / M) := Nat.mul_dvd_mul_left M hbd
        _ = A := Nat.mul_div_cancel' hMA
  · rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.mul_sum, hB'sum,
      Nat.mul_div_cancel' hMdvd]
    omega
  · calc (Z ∪ B'.image (fun b => M * b)).card ≤ Z.card + (B'.image (fun b => M * b)).card :=
          Finset.card_union_le _ _
      _ ≤ Z.card + k := Nat.add_le_add_left (Finset.card_image_le.trans hB'card) _

/-! ### Elementary estimates -/

/-- `⌊(1/2) x⌋₊ = x / 2` for natural `x`. -/
theorem floor_half (x : ℕ) : ⌊(1 / 2 : ℝ) * x⌋₊ = x / 2 := by
  rw [show (1 / 2 : ℝ) * x = (x : ℝ) / (2 : ℕ) by push_cast; ring]
  exact Nat.floor_div_eq_div x 2

/-- `⌊(1/4) x⌋₊ = x / 4` for natural `x`. -/
theorem floor_quarter (x : ℕ) : ⌊(1 / 4 : ℝ) * x⌋₊ = x / 4 := by
  rw [show (1 / 4 : ℝ) * x = (x : ℝ) / (4 : ℕ) by push_cast; ring]
  exact Nat.floor_div_eq_div x 4

/-- `⌊1 · x⌋₊ = x` for natural `x`. -/
theorem floor_one_mul (x : ℕ) : ⌊(1 : ℝ) * x⌋₊ = x := by simp

/-- `⌊2 x⌋₊ = 2 x` for natural `x`. -/
theorem floor_two_mul (x : ℕ) : ⌊(2 : ℝ) * x⌋₊ = 2 * x := by
  rw [show (2 : ℝ) * x = ((2 * x : ℕ) : ℝ) by push_cast; ring]
  exact Nat.floor_natCast _

/-- The logarithm of a product of nonzero natural numbers is the sum of their logarithms. -/
theorem log_prod_cast (S : Finset ℕ) (hS : ∀ p ∈ S, p ≠ 0) :
    Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, Real.log p := by
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast hS p hp

end ShortSums
