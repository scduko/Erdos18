/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Representatives
public import Erdos18.Primorial

/-!
# Theorem 1: `h(N) ≪ (log n)²` for `n# ∣ N ∣ n!`

Write `N = F P` with `P = n#`. The proof is two applications of the reduction step
`SumDiv.reduce` (paper, Section 2).
* For `0 ≤ y < F`, adjoin prime factors of `F` to `D₀` until `y / D₀ ≤ e^{4T}`, so that `D₀ = 1` or
  `e^{3T} < y / D₀`. Take `W ≡ y (mod D₀)`, `W ≤ D₀ e^{2T}`, from `representatives` and delete its
  terms divisible by `D₀`. The quotient `(y - W) / D₀ ≤ e^{4T}` is a sum of `O(L log L)` distinct
  divisors of `P₀ ∣ N / D₀` (`local_P0`). This is `ypart`.
* For `0 ≤ R ≤ N`, represent `y = R mod F` by `ypart`. Its terms are `< F`, and the quotient
  `R / F ≤ n#` is a sum of `O(L²)` distinct divisors of `n# = N / F` (`primorial_sumDiv`).
-/

@[expose] public section

open Finset Real Filter

namespace ShortSums

namespace UpperBoundAux

/-- Adjoining prime factors of `F` one at a time: some `d ∣ m` has `y ≤ A d` and either `d = 1` or
`A d < K y`. -/
theorem exists_D {F : ℕ} (hF : F ≠ 0) {K : ℝ} (hK : ∀ p : ℕ, p.Prime → p ∣ F → (p : ℝ) < K)
    {A : ℝ} (hA : 0 < A) (y : ℝ) (m : ℕ) (hm : m ∣ F) (hy : y ≤ A * m) :
    ∃ d : ℕ, d ∣ m ∧ y ≤ A * d ∧ (d = 1 ∨ A * d < K * y) := by
  induction m using UniqueFactorizationMonoid.induction_on_prime generalizing y with
  | h₁ =>
    exact absurd (Nat.eq_zero_of_zero_dvd hm) hF
  | h₂ x hx =>
    rw [Nat.isUnit_iff] at hx
    subst hx
    exact ⟨1, dvd_rfl, by simpa using hy, Or.inl rfl⟩
  | h₃ a p ha hp ih =>
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have haF : a ∣ F := (dvd_mul_left a p).trans hm
    by_cases hya : y ≤ A * a
    · obtain ⟨d, hd, h1, h2⟩ := ih y haF hya
      exact ⟨d, hd.trans (dvd_mul_left a p), h1, h2⟩
    · rw [not_le] at hya
      refine ⟨p * a, dvd_rfl, hy, Or.inr ?_⟩
      have hpK : (p : ℝ) < K := hK p hp' ((dvd_mul_right p a).trans hm)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
      have ha0 : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
      have hAa : 0 < A * a := mul_pos hA ha0
      have hy0 : 0 < y := hAa.trans hya
      push_cast
      nlinarith [mul_pos (sub_pos.mpr hpK) hy0, mul_pos hp0 (sub_pos.mpr hya)]

/-- The `y`-part: `0 ≤ y < N / n#` is a sum of at most `k₅ + kL` distinct divisors of `N`, given
the conclusions of `representatives` and `local_P0` at `n`. Take `D₀` from `exists_D` and
`W ≡ y (mod D₀)`, delete the terms of `W` divisible by `D₀`, and reduce modulo `D₀`
(`SumDiv.reduce`); the quotient is at most `e^{4T}`. -/
theorem ypart {n N k₅ kL : ℕ} {T : ℝ} (hT : 0 < T) (hP : primorial n ∣ N)
    (hN : N ∣ n.factorial) (hhalf : ((n / 2 : ℕ) : ℝ) < Real.exp T)
    (hrep : ∀ D₀ : ℕ, D₀ ∣ N / primorial n → ∀ r : ℕ, ∃ Zw : Finset ℕ, Zw ⊆ N.divisors ∧
      Zw.card ≤ k₅ ∧ (∑ u ∈ Zw, u) ≡ r [MOD D₀] ∧
      ((∑ u ∈ Zw, u : ℕ) : ℝ) ≤ D₀ * Real.exp (2 * T))
    (hloc : ∀ y : ℕ, (y : ℝ) ≤ Real.exp (4 * T) → SumDiv (primorial (n / 4)) y kL)
    (y : ℕ) (hy : y < N / primorial n) : SumDiv N y (k₅ + kL) := by
  set P := primorial n with hPdef
  set F := N / P with hFdef
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact Nat.factorial_ne_zero n (Nat.eq_zero_of_zero_dvd hN)
  have hFP : F * P = N := Nat.div_mul_cancel hP
  have hF0 : F ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hFP
    exact hN0 hFP.symm
  have hK : ∀ p : ℕ, p.Prime → p ∣ F → (p : ℝ) < Real.exp T := fun p hp hpF =>
    lt_of_le_of_lt (Nat.cast_le.mpr (RepresentativesAux.prime_le_half_of_dvd hP hN hp hpF)) hhalf
  have hyF : (y : ℝ) ≤ Real.exp (4 * T) * F := by
    have : (y : ℝ) ≤ F := by exact_mod_cast hy.le
    nlinarith [(Nat.cast_nonneg F : (0 : ℝ) ≤ F), Real.one_le_exp (by linarith : 0 ≤ 4 * T)]
  obtain ⟨D₀, hD₀F, hyD, hcase⟩ := exists_D hF0 hK (Real.exp_pos (4 * T)) y F dvd_rfl hyF
  have hD₀pos : 0 < D₀ := Nat.pos_of_ne_zero fun h => hF0 (Nat.eq_zero_of_zero_dvd (h ▸ hD₀F))
  have hD₀N : D₀ ∣ N := hD₀F.trans (Nat.div_dvd_of_dvd hP)
  obtain ⟨Zw, hZsub, hZcard, hZmod, hZle⟩ := hrep D₀ hD₀F y
  set Z := Zw.filter fun u => ¬ D₀ ∣ u with hZdef
  have hsplit := Finset.sum_filter_add_sum_filter_not Zw (fun u => D₀ ∣ u) (fun u => u)
  have hmod : (∑ u ∈ Z, u) ≡ y [MOD D₀] := by
    have h0 : (∑ u ∈ Zw with D₀ ∣ u, u) ≡ 0 [MOD D₀] :=
      Nat.modEq_zero_iff_dvd.2 (Finset.dvd_sum fun u hu => (Finset.mem_filter.1 hu).2)
    have h1 := (Nat.ModEq.add_right (∑ u ∈ Z, u) h0).symm.trans (hsplit ▸ hZmod)
    rwa [zero_add] at h1
  have hZW : ((∑ u ∈ Z, u : ℕ) : ℝ) ≤ D₀ * Real.exp (2 * T) :=
    le_trans (by exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset _ Zw)) hZle
  have hZy : ∑ u ∈ Z, u ≤ y := by
    rcases hcase with rfl | hlt
    · rw [Finset.sum_eq_zero fun u hu => absurd (one_dvd u) (Finset.mem_filter.1 hu).2]
      exact Nat.zero_le y
    have h3 : Real.exp (2 * T) < Real.exp (3 * T) := Real.exp_lt_exp.mpr (by linarith)
    have h4 : Real.exp (4 * T) = Real.exp T * Real.exp (3 * T) := by
      rw [← Real.exp_add]; ring_nf
    have hD₀R : (0 : ℝ) < D₀ := by exact_mod_cast hD₀pos
    have hy3 : (D₀ : ℝ) * Real.exp (3 * T) < y := by
      have heT := Real.exp_pos T
      rw [h4] at hlt
      nlinarith
    have : ((∑ u ∈ Z, u : ℕ) : ℝ) ≤ y := hZW.trans (by nlinarith)
    exact_mod_cast this
  have hq : (((y - ∑ u ∈ Z, u) / D₀ : ℕ) : ℝ) ≤ Real.exp (4 * T) := by
    have h1 : (y - ∑ u ∈ Z, u) / D₀ * D₀ ≤ y * 1 :=
      (Nat.div_mul_le_self _ _).trans (by rw [mul_one]; exact Nat.sub_le _ _)
    have h2 : (((y - ∑ u ∈ Z, u) / D₀ : ℕ) : ℝ) * D₀ ≤ y := by exact_mod_cast (mul_one y) ▸ h1
    have hD₀R : (0 : ℝ) < D₀ := by exact_mod_cast hD₀pos
    nlinarith
  have hP₀ : primorial (n / 4) ∣ N / D₀ := by
    rw [Nat.dvd_div_iff_mul_dvd hD₀N, ← hFP]
    exact mul_dvd_mul hD₀F (primorial_dvd_primorial (Nat.div_le_self n 4))
  have hND₀ : N / D₀ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hD₀N) hD₀pos).ne'
  refine (SumDiv.reduce hN0 hD₀N Z (fun u hu => ?_) hmod hZy
    ((hloc _ hq).of_dvd hP₀ hND₀)).mono (Nat.add_le_add_right ?_ _)
  · exact ⟨Nat.dvd_of_mem_divisors (hZsub (Finset.mem_filter.1 hu).1), (Finset.mem_filter.1 hu).2⟩
  · exact (Finset.card_filter_le _ _).trans hZcard

/-- `n / 2 < e^T` once `n ≥ 10¹³` (from `e^x ≥ x² / 2`). -/
theorem half_lt_exp {n : ℕ} (hn : 10 ^ 13 ≤ n) : ((n / 2 : ℕ) : ℝ) < Real.exp (bigT n) := by
  have hnR : (10 : ℝ) ^ 13 ≤ n := by exact_mod_cast hn
  have h1 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
  have h2 := Real.pow_div_factorial_le_exp (x := bigT n) (by unfold bigT; positivity) 2
  unfold bigT at h2 ⊢
  norm_num [Nat.factorial] at h2
  nlinarith

/-- `⌊a b⌋₊ ≤ |a| b` for `b ≥ 0`. -/
theorem floor_le_abs (a b : ℝ) (hb : 0 ≤ b) : (⌊a * b⌋₊ : ℝ) ≤ |a| * b :=
  le_trans (Nat.cast_le.mpr (Nat.floor_le_floor (mul_le_mul_of_nonneg_right (le_abs_self a) hb)))
    (Nat.floor_le (by positivity))

end UpperBoundAux

/-- **Theorem 1 (upper bound).** For large `n` and `n# ∣ N ∣ n!`, every `0 ≤ R ≤ N` is a sum of
at most `C (log n)²` distinct divisors of `N`. -/
theorem sumDiv_of_primorial_dvd : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, primorial n ∣ N →
    N ∣ n.factorial → ∀ R ≤ N, SumDiv N R ⌊C * Real.log n ^ 2⌋₊ := by
  obtain ⟨CP, hCP⟩ := primorial_sumDiv
  obtain ⟨C₅, n₅, h₅⟩ := representatives
  obtain ⟨CL, nL, hL⟩ := local_P0
  refine ⟨4 * |CP| + |C₅| + |CL|, max (max n₅ nL) (10 ^ 13), fun n hn N hP hN R hR => ?_⟩
  have hn₅ : n₅ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnL : nL ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn13 : 10 ^ 13 ≤ n := le_trans (le_max_right _ _) hn
  set P := primorial n with hPdef
  set F := N / P with hFdef
  set L := Real.log n with hLdef
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact Nat.factorial_ne_zero n (Nat.eq_zero_of_zero_dvd hN)
  have hFP : F * P = N := Nat.div_mul_cancel hP
  have hF0 : F ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hFP
    exact hN0 hFP.symm
  have hFpos : 0 < F := Nat.pos_of_ne_zero hF0
  have hz : R / F ≤ P := Nat.div_le_of_le_mul (hFP ▸ hR)
  have hT : 0 < bigT n := by
    unfold bigT
    have : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn13
    positivity
  obtain ⟨Y, hYsub, hYsum, hYcard⟩ := UpperBoundAux.ypart (k₅ := ⌊C₅ * L ^ 2⌋₊) hT hP hN
    (UpperBoundAux.half_lt_exp hn13)
    (fun D₀ hD₀ r => by
      obtain ⟨Zw, h1, h2, h3, h4⟩ := h₅ n hn₅ N hP hN D₀ hD₀ r
      exact ⟨Zw, h1, Nat.le_floor h2, h3, h4⟩)
    (fun y hy => hL n hnL y hy) (R % F) (Nat.mod_lt R hFpos)
  -- reduce modulo `F`: the terms of `Y` are `≤ R % F < F`, and `(R - R % F) / F = R / F ≤ n#`
  have hq : (R - ∑ y ∈ Y, y) / F = R / F := by
    have := Nat.div_add_mod R F
    rw [hYsum, show R - R % F = F * (R / F) by omega, Nat.mul_div_cancel_left _ hFpos]
  refine (SumDiv.reduce hN0 (Nat.div_dvd_of_dvd hP) Y (fun b hb => ⟨Nat.dvd_of_mem_divisors
    (hYsub hb), fun hFb => ?_⟩) (hYsum ▸ Nat.mod_modEq R F) (hYsum ▸ Nat.mod_le R F)
    (by rw [Nat.div_div_self hP hN0, hq]; exact hCP n (R / F) hz)).mono (Nat.le_floor ?_)
  · have hb0 : 0 < b := Nat.pos_of_mem_divisors (hYsub hb)
    have hbY : b ≤ R % F := hYsum ▸ Finset.single_le_sum (f := fun x => x)
      (fun _ _ => Nat.zero_le _) hb
    have := Nat.le_of_dvd hb0 hFb
    have := Nat.mod_lt R hFpos
    omega
  -- the numerical bound
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast le_trans (by norm_num) hn13
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogLL : Real.log L ≤ L := Real.log_le_self hL0
  have hlog2 : Real.log (n + 2) ≤ 2 * L := by
    rw [hLdef, ← Real.log_rpow (by linarith)]
    refine Real.log_le_log (by linarith) ?_
    norm_num
    nlinarith
  have hlog2' : 0 ≤ Real.log (n + 2) := Real.log_nonneg (by linarith)
  have e1 : ((⌊CP * Real.log (n + 2) ^ 2⌋₊ : ℕ) : ℝ) ≤ |CP| * Real.log (n + 2) ^ 2 :=
    UpperBoundAux.floor_le_abs _ _ (by positivity)
  have e2 : ((Y.card : ℕ) : ℝ) ≤ |C₅| * L ^ 2 + |CL| * (L * Real.log L) := by
    have h := Nat.cast_le (α := ℝ).mpr hYcard
    push_cast at h
    have := UpperBoundAux.floor_le_abs C₅ (L ^ 2) (by positivity)
    have := UpperBoundAux.floor_le_abs CL (L * Real.log L) (by positivity)
    rw [← mul_assoc] at this
    linarith
  have e3 : Real.log (n + 2) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have e4 : L * Real.log L ≤ L ^ 2 := by nlinarith
  have hCP0 := abs_nonneg CP
  have hCL0 := abs_nonneg CL
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left e3 hCP0, mul_le_mul_of_nonneg_left e4 hCL0]

end ShortSums
