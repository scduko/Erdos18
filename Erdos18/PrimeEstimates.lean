/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Defs

/-!
# Prime number estimates

All analytic input comes from Mathlib's prime number theorem in the form
`Chebyshev.tendsto_theta_div_atTop : θ(x)/x → 1`. We also count squarefree integers.
-/

@[expose] public section

open Finset Real

namespace ShortSums

open Chebyshev in
/-- The prime number theorem in the form `θ(x) = x + o(x)`. -/
theorem theta_near (δ : ℝ) (hδ : 0 < δ) : ∃ X : ℝ, ∀ x ≥ X, |theta x - x| ≤ δ * x := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_theta_div_atTop δ hδ
  refine ⟨max N 1, fun x hx => ?_⟩
  have hx1 : 0 < x := by linarith [le_max_right N 1]
  have h1 := hN x (le_trans (le_max_left _ _) hx)
  rw [Real.dist_eq] at h1
  have h2 : θ x - x = (θ x / x - 1) * x := by field_simp
  rw [h2, abs_mul, abs_of_pos hx1]
  exact mul_le_mul_of_nonneg_right h1.le hx1.le

/-- `p ∈ primesIoc a b` if and only if `p` is a prime with `a < p ≤ b`. -/
theorem mem_primesIoc {a b p : ℕ} : p ∈ primesIoc a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  simp [primesIoc, and_assoc]

/-- The primes in `(a, b]` are the primes `≤ b` that are not `≤ a`. -/
theorem primesIoc_eq_sdiff {a b : ℕ} : primesIoc a b = Nat.primesLE b \ Nat.primesLE a := by
  ext p
  simp only [mem_primesIoc, mem_sdiff, Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp]
  omega

/-- For `a ≤ b`, `b# = a# ∏_{a < p ≤ b} p`. -/
theorem primorial_eq_mul_prod_primesIoc {a b : ℕ} (h : a ≤ b) :
    primorial b = primorial a * ∏ p ∈ primesIoc a b, p := by
  rw [primorial_eq_prod_primesLE, primorial_eq_prod_primesLE, primesIoc_eq_sdiff, mul_comm,
    prod_sdiff (Nat.primesLE_mono h)]

open Chebyshev in
/-- For `a ≤ b`, `∑_{a < p ≤ b} log p = θ(b) - θ(a)`. -/
theorem sum_log_primesIoc {a b : ℕ} (h : a ≤ b) :
    ∑ p ∈ primesIoc a b, Real.log p = theta b - theta a := by
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log, primesIoc_eq_sdiff,
    eq_sub_iff_add_eq, sum_sdiff (Nat.primesLE_mono h)]

open Chebyshev in
/-- `θ(c x) = c x + O(δ c x)` along the naturals, for a fixed `c ≥ 0`. -/
theorem theta_near_mul (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : 0 ≤ c) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x → |θ (c * x) - c * x| ≤ δ * (c * x) := by
  rcases hc.eq_or_lt with rfl | hc
  · exact ⟨0, fun x _ => by simp [theta_zero]⟩
  obtain ⟨Y, hY⟩ := theta_near δ hδ
  refine ⟨⌈Y / c⌉₊, fun x hx => hY _ ?_⟩
  have h1 : Y / c ≤ x := (Nat.le_ceil _).trans (by exact_mod_cast hx)
  rw [div_le_iff₀ hc] at h1
  linarith

open Chebyshev in
/-- `∑_{ax < p ≤ bx} log p = θ(bx) - θ(ax)`. -/
theorem sum_log_primesIoc_floor (a b : ℝ) (hab : a ≤ b) (x : ℕ) :
    ∑ p ∈ primesIoc ⌊a * x⌋₊ ⌊b * x⌋₊, Real.log p = θ (b * x) - θ (a * x) := by
  rw [sum_log_primesIoc, ← theta_eq_theta_coe_floor, ← theta_eq_theta_coe_floor]
  exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))

/-- For `0 ≤ a < b`, the primes in `(a x, b x]` have `∑ log p` between `(b-a) x / 2` and
`2 (b-a) x` for large `x`. -/
theorem eventually_sum_log_primesIoc (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ X : ℕ, ∀ x ≥ X, ((b - a) / 2) * x ≤
        ∑ p ∈ primesIoc ⌊a * x⌋₊ ⌊b * x⌋₊, Real.log p ∧
      ∑ p ∈ primesIoc ⌊a * x⌋₊ ⌊b * x⌋₊, Real.log p ≤ 2 * (b - a) * x := by
  have hab' : 0 < a + b := by linarith
  set δ := (b - a) / (2 * (a + b)) with hδdef
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  have hδab : δ * (a + b) = (b - a) / 2 := by
    rw [hδdef]; field_simp
  obtain ⟨Xa, hXa⟩ := theta_near_mul δ hδ a ha
  obtain ⟨Xb, hXb⟩ := theta_near_mul δ hδ b (by linarith)
  refine ⟨max Xa Xb, fun x hx => ?_⟩
  rw [sum_log_primesIoc_floor a b hab.le]
  have h1 := abs_le.mp (hXa x (le_trans (le_max_left _ _) hx))
  have h2 := abs_le.mp (hXb x (le_trans (le_max_right _ _) hx))
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have h3 : δ * (a * x) + δ * (b * x) = (b - a) / 2 * x := by
    rw [← hδab]; ring
  constructor
  · nlinarith
  · nlinarith

/-- For `0 ≤ a < b`, there are at least `(b-a) x / (4 log x)` primes in `(a x, b x]` for large
`x`. -/
theorem eventually_card_primesIoc_ge (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ X : ℕ, ∀ x ≥ X, (b - a) * x / (4 * Real.log x) ≤ (primesIoc ⌊a * x⌋₊ ⌊b * x⌋₊).card := by
  obtain ⟨X₀, hX₀⟩ := eventually_sum_log_primesIoc a b ha hab
  have hb : 0 < b := by linarith
  refine ⟨max X₀ (max 2 ⌈b⌉₊), fun x hx => ?_⟩
  have hxX₀ : X₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxb : b ≤ x := by
    have : ⌈b⌉₊ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    exact (Nat.le_ceil b).trans (by exact_mod_cast this)
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set S := primesIoc ⌊a * x⌋₊ ⌊b * x⌋₊ with hS
  have hlow := (hX₀ x hxX₀).1
  have hp : ∀ p ∈ S, Real.log p ≤ 2 * Real.log x := by
    intro p hpS
    have hpS' := mem_primesIoc.mp hpS
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpS'.2.2.pos
    have hpb : (p : ℝ) ≤ b * x :=
      (Nat.cast_le.mpr hpS'.2.1).trans (Nat.floor_le (by positivity))
    calc Real.log p ≤ Real.log (b * x) := Real.log_le_log hp0 hpb
      _ = Real.log b + Real.log x := Real.log_mul hb.ne' hx0.ne'
      _ ≤ Real.log x + Real.log x := by gcongr
      _ = 2 * Real.log x := by ring
  have hsum := Finset.sum_le_card_nsmul S (fun p => Real.log p) _ hp
  rw [nsmul_eq_mul] at hsum
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- For `0 < a < b`, there are at most `4 (b-a) x / log x` primes in `(a x, b x]` for large `x`. -/
theorem eventually_card_primesIoc_le (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ X : ℕ, ∀ x ≥ X, ((primesIoc ⌊a * x⌋₊ ⌊b * x⌋₊).card : ℝ) ≤ 4 * (b - a) * x / Real.log x := by
  obtain ⟨X₀, hX₀⟩ := eventually_sum_log_primesIoc a b ha.le hab
  refine ⟨max X₀ (max 2 ⌈1 / a ^ 2⌉₊), fun x hx => ?_⟩
  have hxX₀ : X₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxa : 1 / a ^ 2 ≤ x := by
    have : ⌈1 / a ^ 2⌉₊ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hloga : 0 ≤ Real.log x + 2 * Real.log a := by
    have h1 : 1 ≤ x * a ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hxa; linarith
    have h2 := Real.log_nonneg h1
    rw [Real.log_mul hx0.ne' (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  set S := primesIoc ⌊a * x⌋₊ ⌊b * x⌋₊ with hS
  have hup := (hX₀ x hxX₀).2
  have hp : ∀ p ∈ S, Real.log x / 2 ≤ Real.log p := by
    intro p hpS
    have hpS' := mem_primesIoc.mp hpS
    have hpa : a * x ≤ p := by
      have h1 : ⌊a * x⌋₊ + 1 ≤ p := hpS'.1
      have h2 := Nat.lt_floor_add_one (a * x)
      have h3 : ((⌊a * x⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast h1
      push_cast at h3
      linarith
    calc Real.log x / 2 ≤ Real.log a + Real.log x := by linarith
      _ = Real.log (a * x) := (Real.log_mul ha.ne' hx0.ne').symm
      _ ≤ Real.log p := Real.log_le_log (by positivity) hpa
  have hsum := Finset.card_nsmul_le_sum S (fun p => Real.log p) _ hp
  rw [nsmul_eq_mul] at hsum
  rw [le_div_iff₀ hlogx]
  nlinarith

/-! ### Squarefree integers -/

/-- `∑_{2 ≤ j ≤ N} 1/j² ≤ 3/4 - 1/N` for `N ≥ 2` (telescoping). -/
theorem sum_inv_sq_Icc_two_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Icc 2 N, 1 / ((j : ℝ) * j) ≤ 3 / 4 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have key : 1 / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
        1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- `∑_{2 ≤ j ≤ N} 1/j² ≤ 3/4`. -/
theorem sum_inv_sq_Icc_two_le' (N : ℕ) :
    ∑ j ∈ Icc 2 N, 1 / ((j : ℝ) * j) ≤ 3 / 4 := by
  rcases le_or_gt 2 N with hN | hN
  · have := sum_inv_sq_Icc_two_le N hN
    have : (0 : ℝ) ≤ 1 / N := by positivity
    linarith
  · rw [Finset.Icc_eq_empty (by omega)]
    norm_num

/-- A non-squarefree `d ∈ [1, X]` is divisible by `j²` for some `2 ≤ j ≤ X`. -/
theorem not_squarefree_subset (X : ℕ) :
    (Icc 1 X).filter (fun d => ¬ Squarefree d) ⊆
      (Icc 2 X).biUnion (fun j => (Ioc 0 X).filter (fun d => j * j ∣ d)) := by
  intro d hd
  simp only [mem_filter, mem_Icc] at hd
  obtain ⟨⟨hd1, hdX⟩, hsq⟩ := hd
  rw [Squarefree] at hsq
  push Not at hsq
  obtain ⟨j, hjd, hj⟩ := hsq
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at hjd
    omega
  have hj1 : j ≠ 1 := by
    rintro rfl
    exact hj isUnit_one
  have hjj : j * j ≤ d := Nat.le_of_dvd (by omega) hjd
  have hjle : j ≤ j * j := Nat.le_mul_self j
  simp only [mem_biUnion, mem_Icc, mem_filter, mem_Ioc]
  exact ⟨j, ⟨by omega, by omega⟩, ⟨by omega, hdX⟩, hjd⟩

/-- At least a quarter of the integers in `[1, X]` are squarefree. -/
theorem card_squarefree_ge (X : ℕ) :
    (X : ℝ) / 4 ≤ (((Finset.Icc 1 X).filter Squarefree).card : ℝ) := by
  have htot := Finset.card_filter_add_card_filter_not (s := Icc 1 X) Squarefree
  rw [Nat.card_Icc, Nat.add_sub_cancel] at htot
  have hbad : ((((Icc 1 X).filter (fun d => ¬ Squarefree d)).card : ℕ) : ℝ) ≤ 3 * X / 4 := by
    calc ((((Icc 1 X).filter (fun d => ¬ Squarefree d)).card : ℕ) : ℝ)
        ≤ (((Icc 2 X).biUnion (fun j => (Ioc 0 X).filter (fun d => j * j ∣ d))).card : ℝ) := by
          exact_mod_cast card_le_card (not_squarefree_subset X)
      _ ≤ ∑ j ∈ Icc 2 X, (((Ioc 0 X).filter (fun d => j * j ∣ d)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ j ∈ Icc 2 X, ((X / (j * j) : ℕ) : ℝ) := by
          refine sum_congr rfl fun j _ => ?_
          rw [Nat.Ioc_filter_dvd_card_eq_div]
      _ ≤ ∑ j ∈ Icc 2 X, (X : ℝ) * (1 / ((j : ℝ) * j)) := by
          refine sum_le_sum fun j _ => ?_
          rw [mul_one_div]
          exact_mod_cast Nat.cast_div_le
      _ = (X : ℝ) * ∑ j ∈ Icc 2 X, 1 / ((j : ℝ) * j) := by rw [mul_sum]
      _ ≤ (X : ℝ) * (3 / 4) := by
          gcongr
          exact sum_inv_sq_Icc_two_le' X
      _ = 3 * X / 4 := by ring
  have htot' : (((Icc 1 X).filter Squarefree).card : ℝ) +
      (((Icc 1 X).filter (fun d => ¬ Squarefree d)).card : ℝ) = X := by
    exact_mod_cast htot
  linarith

/-- The product of the primes in `(a, b]` is positive. -/
theorem prod_primesIoc_pos (a b : ℕ) : 0 < ∏ p ∈ primesIoc a b, p :=
  Finset.prod_pos fun _ hp => (mem_primesIoc.mp hp).2.2.pos

/-- The primes in `(h, m+1]` are those in `(h, m]`, possibly together with `m + 1`. -/
theorem prod_primesIoc_succ_le (h m : ℕ) :
    ∏ p ∈ primesIoc h (m + 1), p ≤ (m + 1) * ∏ p ∈ primesIoc h m, p := by
  have hsub : primesIoc h (m + 1) ⊆ insert (m + 1) (primesIoc h m) := by
    intro p hp
    rw [mem_primesIoc] at hp
    rw [Finset.mem_insert, mem_primesIoc]
    rcases eq_or_ne p (m + 1) with e | e
    · exact Or.inl e
    · exact Or.inr ⟨hp.1, by omega, hp.2.2⟩
  have hnot : m + 1 ∉ primesIoc h m := fun hm => by
    have := (mem_primesIoc.mp hm).2.1; omega
  calc ∏ p ∈ primesIoc h (m + 1), p ≤ ∏ p ∈ insert (m + 1) (primesIoc h m), p :=
        Nat.le_of_dvd (Finset.prod_pos fun p hp => by
            rcases Finset.mem_insert.mp hp with rfl | hp
            · omega
            · exact (mem_primesIoc.mp hp).2.2.pos)
          (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    _ = (m + 1) * ∏ p ∈ primesIoc h m, p := Finset.prod_insert hnot

/-- A squarefree number whose prime factors are at most `N` divides `N#`. -/
theorem dvd_primorial_of_squarefree {u N : ℕ} (hu : Squarefree u)
    (hp : ∀ p ∈ u.primeFactors, p ≤ N) : u ∣ primorial N := by
  rw [← Nat.prod_primeFactors_of_squarefree hu, primorial_eq_prod_primesLE]
  exact prod_dvd_prod_of_subset _ _ _ fun p hp' =>
    Nat.mem_primesLE.mpr ⟨hp p hp', Nat.prime_of_mem_primeFactors hp'⟩

end ShortSums
