/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.CosetSums
public import Erdos18.PrimeSums

/-!
# Lemma 12

For `n# ∣ N ∣ n!`, `F = N / n#` and `D₀ ∣ F`, every residue modulo `D₀` has a representative
`0 ≤ W ≤ D₀ e^{2T}` that is a sum of `O(L²)` distinct divisors of `N`.

Proof (paper, Section 9): choose the radices in reverse order. While
`log D > C₀ n L^{2/3}`, put `β = log D / (C₀ n L)`; the primes of `D` below `n^β` contribute
`≤ (1/2) log D` (`sum_log_div_pred_le`, `v_p(n!) ≤ n/(p-1)`), primes above `n/4` contribute `O(n)`,
so prime factors of `D` in `[n^β, n/4]` give `B` with `T/2 ≤ log B ≤ T`. `cosetsums` with `20` fresh
primes `t_i ∈ (n/2, n]` gives `U, M, Σ`; `M` is the last radix and `D ← D/M` (`log D` drops by
`≥ T/8`, so `O(L)` steps). At the end `log D_* ≤ C₀ n L^{2/3}` and `near_ordinary` represents
`0, …, D_* - 1` with `O(L^{5/3} log L)` terms. Reverse: `W = W' + (D'/U) Z`, eq. (12). The
total is `O(L ∑ log(2/β)) = O(L² ∫₀¹ log(2/t) dt) = O(L²)`.

Formally, `RepresentativesAux.Claim` is proved by strong induction on `D ∣ F`: the summands of a
representative modulo `D` either have all prime factors `≤ n/2` (from `near_ordinary`), or carry
a prime `t ∈ Avail ⊆ (n/2, n]` as their only prime factor above `n/2` (`Good`); the count
is at most `K₁ L² Φ(β(D)) + K₂ L²` with `Φ(β) = β (1 + log (2/β)) ≤ 2`, and one step costs
`C₄ L log(2/β) ≤ K₁ L² (Φ(β) - Φ(β'))` (`count_step`).
-/

@[expose] public section

open Finset Real

namespace ShortSums

namespace RepresentativesAux

/-- `Φ(β) = β (1 + log (2/β))`, an antiderivative-type bound for `log (2/t)`. -/
noncomputable def Phi (β : ℝ) : ℝ := β * (1 + Real.log (2 / β))

theorem phi_nonneg {β : ℝ} (h0 : 0 ≤ β) (h2 : β ≤ 2) : 0 ≤ Phi β := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp [Phi]
  have : 0 ≤ Real.log (2 / β) := Real.log_nonneg (by rw [le_div_iff₀ hpos]; linarith)
  unfold Phi; positivity

theorem phi_le_two {β : ℝ} (h0 : 0 ≤ β) : Phi β ≤ 2 := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp [Phi]
  have h := Real.log_le_sub_one_of_pos (show 0 < 2 / β by positivity)
  have h' : β * Real.log (2 / β) ≤ β * (2 / β - 1) := mul_le_mul_of_nonneg_left h hpos.le
  have h'' : β * (2 / β - 1) = 2 - β := by field_simp
  unfold Phi; nlinarith

theorem phi_sub_ge {β β' : ℝ} (h0 : 0 ≤ β') (h1 : β' ≤ β) :
    (β - β') * Real.log (2 / β) ≤ Phi β - Phi β' := by
  rcases h0.eq_or_lt with rfl | hpos'
  · have : 0 ≤ β := h1
    simp only [Phi, zero_mul, sub_zero]
    nlinarith
  have hpos : 0 < β := lt_of_lt_of_le hpos' h1
  have hl : Real.log (β / β') ≤ β / β' - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hl' : β' * Real.log (β / β') ≤ β' * (β / β' - 1) := mul_le_mul_of_nonneg_left hl hpos'.le
  have he : β' * (β / β' - 1) = β - β' := by field_simp
  rw [Real.log_div hpos.ne' hpos'.ne'] at hl'
  simp only [Phi]
  rw [Real.log_div (by norm_num) hpos.ne', Real.log_div (by norm_num) hpos'.ne']
  nlinarith

/-- `log x ^ 2 ≤ c x` for large `x`. -/
theorem eventually_log_sq {c : ℝ} (hc : 0 < c) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x → Real.log x ^ 2 ≤ c * x := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have h4 := (h.eventually (gt_mem_nhds hc)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h4
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨h5, h6⟩ := hX x hx
  simp only [Function.comp_apply, one_mul, add_zero] at h5
  have hx0 : (0 : ℝ) < x := by exact_mod_cast h6
  rw [div_lt_iff₀ hx0] at h5
  linarith


theorem log_prod_pow (S : Finset ℕ) (f : ℕ → ℕ) (hS : ∀ p ∈ S, p ≠ 0) :
    Real.log ((∏ p ∈ S, p ^ f p : ℕ) : ℝ) = ∑ p ∈ S, (f p : ℝ) * Real.log p := by
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := hS p hp
    positivity

theorem prod_primeFactors_pow {D : ℕ} (hD : D ≠ 0) :
    ∏ p ∈ D.primeFactors, p ^ D.factorization p = D := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hD]
  rw [Finsupp.prod, Nat.support_factorization]

theorem log_eq_sum {D : ℕ} (hD : D ≠ 0) :
    Real.log D = ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← prod_primeFactors_pow hD]
  exact log_prod_pow _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- Prime factors of a partial product `∏_{p ∈ S} p^{f p}` of primes lie in `S`. -/
theorem mem_of_dvd_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ) {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ ∏ p ∈ S, p ^ f p) : q ∈ S := by
  obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd hdvd
  have := (Nat.prime_dvd_prime_iff_eq hq (hS p hp)).1 (hq.dvd_of_dvd_pow hqp)
  rwa [this]

/-- A prime dividing `n!` and greater than `n / 2` occurs exactly once in `n!`. -/
theorem factorization_factorial_eq_one {n p : ℕ} (hp : p.Prime) (h1 : n / 2 < p) (h2 : p ≤ n) :
    (n.factorial).factorization p = 1 := by
  have hn : n ≠ 0 := by have := hp.pos; omega
  have hlog : Nat.log p n < 2 := by
    rw [Nat.log_lt_iff_lt_pow hp.one_lt hn]
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
    rw [pow_two]; omega
  rw [Nat.factorization_factorial hp hlog]
  simp only [Nat.Ico_succ_singleton, sum_singleton, pow_one]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem prime_le_half_of_dvd {n N p : ℕ} (hN1 : primorial n ∣ N) (hN2 : N ∣ n.factorial)
    (hp : p.Prime) (hpF : p ∣ N / primorial n) : p ≤ n / 2 := by
  by_contra h
  rw [not_le] at h
  have hFN : N / primorial n * primorial n = N := Nat.div_mul_cancel hN1
  have hpn : p ≤ n := by
    rw [← hp.dvd_factorial]
    exact (hpF.trans (Nat.div_dvd_of_dvd hN1)).trans hN2
  have hpP : p ∣ primorial n := hp.dvd_primorial_iff.2 hpn
  have hpp : p * p ∣ n.factorial := by
    have := mul_dvd_mul hpF hpP
    rw [hFN] at this
    exact this.trans hN2
  have h2 : 2 ≤ (n.factorial).factorization p := by
    have := (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero hp.ne_zero)
      (Nat.factorial_ne_zero n)).2 hpp p
    rwa [Nat.factorization_mul hp.ne_zero hp.ne_zero, Finsupp.add_apply,
      hp.factorization_self] at this
  rw [factorization_factorial_eq_one hp h hpn] at h2
  omega

theorem factorization_factorial_le_four {n p : ℕ} (hp : p.Prime) (hn : 16 ≤ n) (h : n / 4 < p) :
    (n.factorial).factorization p ≤ 4 := by
  refine (Nat.factorization_factorial_le_div_pred hp n).trans ?_
  have : n < 5 * (p - 1) := by omega
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith))

theorem factorization_le_of_dvd_factorial {n D p : ℕ} (hD : D ∣ n.factorial) :
    D.factorization p ≤ (n.factorial).factorization p := by
  have hD0 : D ≠ 0 := fun h => Nat.factorial_ne_zero n (zero_dvd_iff.1 (h ▸ hD))
  exact (Nat.factorization_le_iff_dvd hD0 (Nat.factorial_ne_zero n)).2 hD p

/-- Primes below `n^β` contribute at most `|C| β n log n` to `log D`. -/
theorem small_sum_le {C : ℝ} (hC : ∀ u : ℕ, 2 ≤ u →
      ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) ≤ C * Real.log u)
    {n D : ℕ} (hn : 1 ≤ n) (hD : D ∣ n.factorial) {β : ℝ} (hβ : 0 ≤ β) (S : Finset ℕ)
    (hS : S ⊆ D.primeFactors) (hSβ : ∀ p ∈ S, (p : ℝ) < (n : ℝ) ^ β) :
    ∑ p ∈ S, (D.factorization p : ℝ) * Real.log p ≤ |C| * β * n * Real.log n := by
  set u := ⌊(n : ℝ) ^ β⌋₊ with hu
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ p ∈ S, (D.factorization p : ℝ) * Real.log p ≤
      n * (Real.log p / ((p : ℝ) - 1)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (hS hp)
    have h1 : D.factorization p ≤ n / (p - 1) :=
      (factorization_le_of_dvd_factorial hD).trans (Nat.factorization_factorial_le_div_pred hpp n)
    have h2 : (D.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
      have h3 : ((n / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
      rw [Nat.cast_sub hpp.one_le, Nat.cast_one] at h3
      exact le_trans (by exact_mod_cast h1) h3
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    calc (D.factorization p : ℝ) * Real.log p ≤ (n : ℝ) / ((p : ℝ) - 1) * Real.log p :=
          mul_le_mul_of_nonneg_right h2 hlog
      _ = n * (Real.log p / ((p : ℝ) - 1)) := by ring
  have hsub : S ⊆ (Finset.Icc 1 u).filter Nat.Prime := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (hS hp)
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨hpp.one_le, Nat.le_floor (hSβ p hp).le⟩, hpp⟩
  have hnonneg : ∀ p ∈ (Finset.Icc 1 u).filter Nat.Prime, p ∉ S →
      0 ≤ (n : ℝ) * (Real.log p / ((p : ℝ) - 1)) := by
    intro p hp _
    simp only [mem_filter, mem_Icc] at hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.1
    have : 0 ≤ Real.log p := Real.log_nonneg this
    have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    positivity
  have hbound : ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) ≤
      |C| * (β * Real.log n) := by
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    by_cases hu2 : 2 ≤ u
    · have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
      have hlu : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast (show 1 ≤ u by omega))
      have hlu' : Real.log u ≤ β * Real.log n := by
        rw [← Real.log_rpow hn0]
        exact Real.log_le_log hu0 (Nat.floor_le (by positivity))
      calc _ ≤ C * Real.log u := hC u hu2
        _ ≤ |C| * Real.log u := mul_le_mul_of_nonneg_right (le_abs_self C) hlu
        _ ≤ |C| * (β * Real.log n) := mul_le_mul_of_nonneg_left hlu' (abs_nonneg C)
    · have hempty : (Finset.Icc 1 u).filter Nat.Prime = ∅ := by
        ext p
        simp only [mem_filter, mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro hp hpr
        have := hpr.two_le
        omega
      rw [hempty, sum_empty]
      positivity
  calc ∑ p ∈ S, (D.factorization p : ℝ) * Real.log p
      ≤ ∑ p ∈ S, n * (Real.log p / ((p : ℝ) - 1)) := sum_le_sum hterm
    _ ≤ ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, n * (Real.log p / ((p : ℝ) - 1)) :=
        sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = n * ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) :=
        (mul_sum _ _ _).symm
    _ ≤ n * (|C| * (β * Real.log n)) := mul_le_mul_of_nonneg_left hbound hn0.le
    _ = |C| * β * n * Real.log n := by ring

open Chebyshev in
/-- Primes above `n/4` contribute at most `12 n` to `log D`. -/
theorem large_sum_le {n D : ℕ} (hn : 16 ≤ n) (hD : D ∣ n.factorial) (S : Finset ℕ)
    (hS : S ⊆ D.primeFactors) (hS4 : ∀ p ∈ S, n / 4 < p) :
    ∑ p ∈ S, (D.factorization p : ℝ) * Real.log p ≤ 12 * n := by
  have hterm : ∀ p ∈ S, (D.factorization p : ℝ) * Real.log p ≤ 4 * Real.log p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (hS hp)
    have h1 : D.factorization p ≤ 4 :=
      (factorization_le_of_dvd_factorial hD).trans
        (factorization_factorial_le_four hpp hn (hS4 p hp))
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hlog
  have hsub : S ⊆ Nat.primesLE n := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (hS hp)
    refine Nat.mem_primesLE.2 ⟨?_, hpp⟩
    rw [← hpp.dvd_factorial]
    exact (Nat.dvd_of_mem_primeFactors (hS hp)).trans hD
  have hnonneg : ∀ p ∈ Nat.primesLE n, p ∉ S → 0 ≤ 4 * Real.log p := by
    intro p hp _
    have := (Nat.mem_primesLE.1 hp).2.one_le
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast this)
    positivity
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hθ := theta_le_log4_mul_x (show (0 : ℝ) ≤ n by positivity)
  rw [theta_eq_sum_primesLE_log] at hθ
  calc ∑ p ∈ S, (D.factorization p : ℝ) * Real.log p ≤ ∑ p ∈ S, 4 * Real.log p :=
        sum_le_sum hterm
    _ ≤ ∑ p ∈ Nat.primesLE n, 4 * Real.log p := sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = 4 * ∑ p ∈ Nat.primesLE n, Real.log p := (mul_sum _ _ _).symm
    _ ≤ 4 * (Real.log 4 * n) := by linarith
    _ ≤ 12 * n := by nlinarith [show (0 : ℝ) ≤ n by positivity]

/-- Choice of `B`: a divisor of `D` with `T/2 ≤ log B ≤ T` and prime factors in `[n^β, n/4]`. -/
theorem exists_B {C : ℝ} (hC : ∀ u : ℕ, 2 ≤ u →
      ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) ≤ C * Real.log u)
    {C₀ : ℝ} (hC₀ : 2 * |C| + 32 ≤ C₀) {n D : ℕ} (hn : 16 ≤ n)
    (hLT : Real.log n ≤ bigT n / 2) (hD : D ∣ n.factorial) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβD : β * (C₀ * n * Real.log n) = Real.log D) (hDbig : 32 * n ≤ Real.log D) :
    ∃ B : ℕ, B ∣ D ∧ bigT n / 2 ≤ Real.log B ∧ Real.log B ≤ bigT n ∧
      ∀ p ∈ B.primeFactors, (n : ℝ) ^ β ≤ p ∧ p ≤ n / 4 := by
  have hD0 : D ≠ 0 := fun h => Nat.factorial_ne_zero n (zero_dvd_iff.1 (h ▸ hD))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set P := D.primeFactors with hP
  set small := P.filter (fun p : ℕ => (p : ℝ) < (n : ℝ) ^ β) with hsmall_def
  set rest := P.filter (fun p : ℕ => ¬ (p : ℝ) < (n : ℝ) ^ β) with hrest_def
  set mid := rest.filter (fun p => p ≤ n / 4) with hmid_def
  set large := rest.filter (fun p => ¬ p ≤ n / 4) with hlarge_def
  set g : ℕ → ℝ := fun p => (D.factorization p : ℝ) * Real.log p with hg
  have hsplit : Real.log D = ∑ p ∈ small, g p + (∑ p ∈ mid, g p + ∑ p ∈ large, g p) := by
    rw [log_eq_sum hD0, sum_filter_add_sum_filter_not rest, sum_filter_add_sum_filter_not P]
  have hsmall := small_sum_le hC (by omega) hD hβ0 small (filter_subset _ _)
    (fun p hp => (mem_filter.1 hp).2)
  have hlarge := large_sum_le hn hD large ((filter_subset _ _).trans (filter_subset _ _))
    (fun p hp => by have := (mem_filter.1 hp).2; omega)
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hC₀pos : 0 < C₀ := by linarith [abs_nonneg C]
  have hsm : |C| * β * n * Real.log n ≤ Real.log D / 2 := by
    have h1 : |C| * β * n * Real.log n = |C| / C₀ * Real.log D := by
      rw [← hβD]; field_simp
    rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ hC₀pos (by norm_num)]
    have : 0 ≤ Real.log D := by linarith [show (0 : ℝ) ≤ n by positivity]
    nlinarith [abs_nonneg C]
  have hmid_prime : ∀ p ∈ mid, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((filter_subset _ _).trans (filter_subset _ _) hp)
  set Dm := ∏ p ∈ mid, p ^ D.factorization p with hDm_def
  have hDm_log : Real.log Dm = ∑ p ∈ mid, g p :=
    log_prod_pow _ _ fun p hp => (hmid_prime p hp).ne_zero
  have hT : bigT n = n / 1000000 := rfl
  have hDm_big : bigT n < Real.log Dm := by
    rw [hDm_log, hT]
    have : (0 : ℝ) < n := hn0
    linarith
  have hDmD : Dm ∣ D := by
    conv_rhs => rw [← prod_primeFactors_pow hD0]
    exact Finset.prod_dvd_prod_of_subset _ _ _ ((filter_subset _ _).trans (filter_subset _ _))
  have hDm0 : 0 < Dm := Nat.pos_of_ne_zero (fun h => hD0 (zero_dvd_iff.1 (h ▸ hDmD)))
  have hTnn : 0 ≤ bigT n := by rw [hT]; positivity
  set E := ⌊Real.exp (bigT n)⌋₊ with hE_def
  have hE1 : 1 ≤ E := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_exp hTnn)
  have hEDm : E < Dm := by
    have h1 : Real.exp (bigT n) < Dm :=
      (Real.lt_log_iff_exp_lt (by exact_mod_cast hDm0)).1 hDm_big
    have h2 : (E : ℝ) < Dm := lt_of_le_of_lt (Nat.floor_le (Real.exp_pos _).le) h1
    exact_mod_cast h2
  have hpA : ∀ p, p.Prime → p ∣ Dm → p ≤ n := by
    intro p hp hpd
    have := (mem_filter.1 (mem_of_dvd_prod_pow hmid_prime _ hp hpd)).2
    omega
  obtain ⟨B, hBDm, hBE, hEB⟩ := NearAux.exists_radix hE1 hpA hEDm
  have hB0 : 0 < B := Nat.pos_of_dvd_of_pos hBDm hDm0
  have hB0' : (0 : ℝ) < B := by exact_mod_cast hB0
  refine ⟨B, hBDm.trans hDmD, ?_, ?_, ?_⟩
  · have h1 : E < B * n := (Nat.div_lt_iff_lt_mul (by omega)).1 hEB
    have h2 : Real.exp (bigT n) < (B : ℝ) * n := by
      have h3 : Real.exp (bigT n) < (E : ℝ) + 1 := Nat.lt_floor_add_one _
      have h4 : ((E + 1 : ℕ) : ℝ) ≤ ((B * n : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h4
      linarith
    have h5 := (Real.lt_log_iff_exp_lt (by positivity)).2 h2
    rw [Real.log_mul hB0'.ne' hn0.ne'] at h5
    linarith
  · rw [Real.log_le_iff_le_exp hB0']
    exact le_trans (by exact_mod_cast hBE) (Nat.floor_le (Real.exp_pos _).le)
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpm := mem_of_dvd_prod_pow hmid_prime _ hpp
      ((Nat.dvd_of_mem_primeFactors hp).trans hBDm)
    have h1 := (mem_filter.1 hpm).2
    have h2 := (mem_filter.1 (mem_filter.1 hpm).1).2
    exact ⟨not_lt.1 h2, h1⟩


/-- The invariant on summands: all prime factors `≤ n/2`, or tagged by a prime `t ∈ Avail` which
is its only prime factor above `n/2`. -/
def Good (n : ℕ) (Avail : Finset ℕ) (u : ℕ) : Prop :=
  (∀ p ∈ u.primeFactors, p ≤ n / 2) ∨ ∃ t ∈ Avail, t ∣ u ∧ ∀ p ∈ u.primeFactors, n / 2 < p → p = t

/-- `r` has a representative modulo `D`, at most `D e^{2T}`, which is a sum of at most `bd`
distinct divisors of `N` satisfying `Good`. -/
def Rep (n N D : ℕ) (Avail : Finset ℕ) (bd : ℝ) (r : ℕ) : Prop :=
  ∃ Zw : Finset ℕ, Zw ⊆ N.divisors ∧ (∑ u ∈ Zw, u) ≡ r [MOD D] ∧
    ((∑ u ∈ Zw, u : ℕ) : ℝ) ≤ D * Real.exp (2 * bigT n) ∧ (Zw.card : ℝ) ≤ bd ∧
    ∀ u ∈ Zw, Good n Avail u

theorem Rep.mono {n N D : ℕ} {Avail : Finset ℕ} {bd bd' : ℝ} {r : ℕ}
    (h : Rep n N D Avail bd r) (hb : bd ≤ bd') : Rep n N D Avail bd' r := by
  obtain ⟨Zw, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Zw, h1, h2, h3, h4.trans hb, h5⟩

theorem Good.mono {n : ℕ} {Avail Avail' : Finset ℕ} {u : ℕ} (h : Good n Avail' u)
    (hA : Avail' ⊆ Avail) : Good n Avail u := by
  rcases h with h | ⟨t, ht, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, hA ht, h1, h2⟩

/-- One step of the reversal: `W = W' + (D'/U) Z` with `Z ∈ Σ`, eq. (12). -/
theorem glue {n N D D' U M a : ℕ} {Avail S : Finset ℕ} {t : Fin 20 → ℕ} {c bd : ℝ}
    (hN1 : primorial n ∣ N) (hN2 : N ∣ n.factorial) (hD : D ∣ N / primorial n)
    (hDD' : D = D' * M) (hM : 2 ≤ M) (hD'0 : 0 < D') (hU : U ∣ D') (hU0 : 0 < U)
    (hAvail : Avail ⊆ primesIoc (n / 2) n) (hSA : S ⊆ Avail) (htS : ∀ i, t i ∈ S)
    (Sig : Finset ℕ)
    (hSig : ∀ z ∈ Sig, (z : ℝ) ≤ Real.exp (2 * bigT n) ∧
          ∃ Zz : Finset ℕ, Zz ⊆ (primorial n).divisors ∧ ∑ u ∈ Zz, u = z ∧
            (Zz.card : ℝ) ≤ c ∧
            ∀ u ∈ Zz, ∃ i, t i ∣ u ∧ ∀ p ∈ u.primeFactors, n / 2 < p → p = t i)
    (hcover : ∀ r : ℕ, r ≡ a [MOD U] → ∃ z ∈ Sig, z ≡ r [MOD U * M])
    (hrec : ∀ r', Rep n N D' (Avail \ S) bd r') (r : ℕ) :
    Rep n N D Avail (bd + c) r := by
  have hN0 : N ≠ 0 := fun h => Nat.factorial_ne_zero n (zero_dvd_iff.1 (h ▸ hN2))
  have hFN : N / primorial n * primorial n = N := Nat.div_mul_cancel hN1
  set q := D' / U with hq_def
  have hqU : q * U = D' := Nat.div_mul_cancel hU
  have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd hD'0 hU) hU0
  have hqD' : q ≤ D' := Nat.div_le_self _ _
  have hD'D : D' ∣ D := hDD' ▸ dvd_mul_right D' M
  have hqF : q ∣ N / primorial n := ((Nat.div_dvd_of_dvd hU).trans hD'D).trans hD
  have hD1 : 1 ≤ D := by rw [hDD']; nlinarith
  set r' := r + (D' - 1) * (q * a) with hr'
  obtain ⟨Zw', hsub', hmod', hsum', hcard', hgood'⟩ := hrec r'
  set W' := ∑ u ∈ Zw', u with hW'
  set s := W' + q * a with hs_def
  have hs : s ≡ r [MOD D'] := by
    have h1 : s ≡ r' + q * a [MOD D'] := Nat.ModEq.add_right _ hmod'
    have h2 : r' + q * a = r + D' * (q * a) := by
      obtain ⟨k, hk⟩ : ∃ k, D' = k + 1 := ⟨D' - 1, by omega⟩
      rw [hr', hk, Nat.add_sub_cancel]
      ring
    rw [h2] at h1
    exact h1.trans (Nat.add_mul_mod_self_left r D' (q * a))
  have hdvd : D' ∣ r + (D - 1) * s := by
    have h1 : r + (D - 1) * s + s = r + D * s := by
      obtain ⟨k, hk⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      ring
    have h3 : r + D * s ≡ r [MOD D'] := by
      obtain ⟨k, hk⟩ := hD'D
      rw [hk, mul_assoc]
      exact Nat.add_mul_mod_self_left r D' (k * s)
    have h2 : r + (D - 1) * s + s ≡ 0 + s [MOD D'] := by
      rw [h1, zero_add]
      exact h3.trans hs.symm
    exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' s h2)
  set w := (r + (D - 1) * s) / D' with hw_def
  have hw : D' * w = r + (D - 1) * s := Nat.mul_div_cancel' hdvd
  obtain ⟨z, hzSig, hz⟩ := hcover (a + U * w) (Nat.add_mul_mod_self_left a U w)
  obtain ⟨hzle, Zz, hZzsub, hZzsum, hZzcard, hZzt⟩ := hSig z hzSig
  have hinj : Set.InjOn (fun u => q * u) (Zz : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hq0 h
  have htprime : ∀ i, (t i).Prime ∧ n / 2 < t i := fun i => by
    have := mem_primesIoc.1 (hAvail (hSA (htS i)))
    exact ⟨this.2.2, this.1⟩
  have hdisj : Disjoint Zw' (Zz.image (fun u => q * u)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨i, hti, -⟩ := hZzt u hu
    have hv0 : q * u ≠ 0 := (Nat.pos_of_mem_divisors (hsub' hv)).ne'
    have htv : t i ∈ (q * u).primeFactors :=
      Nat.mem_primeFactors.2 ⟨(htprime i).1, dvd_mul_of_dvd_right hti q, hv0⟩
    rcases hgood' _ hv with h2 | ⟨t', ht', -, h2⟩
    · have := h2 _ htv
      have := (htprime i).2
      omega
    · have := h2 _ htv (htprime i).2
      rw [← this] at ht'
      exact (Finset.mem_sdiff.1 ht').2 (htS i)
  refine ⟨Zw' ∪ Zz.image (fun u => q * u), ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact hsub' hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      refine Nat.mem_divisors.2 ⟨?_, hN0⟩
      rw [← hFN]
      exact mul_dvd_mul hqF (Nat.dvd_of_mem_divisors (hZzsub hu))
  · rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.mul_sum, hZzsum]
    have h1 : q * z ≡ q * (a + U * w) [MOD q * (U * M)] := Nat.ModEq.mul_left' q hz
    have h2 : q * (U * M) = D := by rw [hDD', ← hqU]; ring
    have h3 : q * (a + U * w) = q * a + D' * w := by rw [← hqU]; ring
    rw [h2, h3] at h1
    have h4 : W' + q * z ≡ W' + (q * a + D' * w) [MOD D] := Nat.ModEq.add_left _ h1
    have h5 : W' + (q * a + D' * w) = r + D * s := by
      rw [hw, ← add_assoc, ← hs_def]
      obtain ⟨k, hk⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      ring
    rw [h5] at h4
    exact h4.trans (Nat.add_mul_mod_self_left r D s)
  · rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.mul_sum, hZzsum]
    have he : 0 ≤ Real.exp (2 * bigT n) := (Real.exp_pos _).le
    have hqD'r : (q : ℝ) ≤ D' := by exact_mod_cast hqD'
    have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hDr : (D : ℝ) = D' * M := by rw [hDD']; push_cast; ring
    rw [Nat.cast_add, Nat.cast_mul]
    have h1 : (q : ℝ) * z ≤ D' * Real.exp (2 * bigT n) :=
      mul_le_mul hqD'r hzle (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hD'r : (0 : ℝ) ≤ D' := Nat.cast_nonneg _
    rw [hDr]
    nlinarith [mul_nonneg (mul_nonneg hD'r he) (show (0 : ℝ) ≤ M - 2 by linarith)]
  · calc ((Zw' ∪ Zz.image (fun u => q * u)).card : ℝ)
        ≤ ((Zw'.card + (Zz.image (fun u => q * u)).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ ((Zw'.card + Zz.card : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_left Finset.card_image_le _
      _ ≤ bd + c := by push_cast; linarith
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact (hgood' v hv).mono Finset.sdiff_subset
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨i, hti, hti'⟩ := hZzt u hu
      have hu0 : u ≠ 0 := (Nat.pos_of_mem_divisors (hZzsub hu)).ne'
      refine Or.inr ⟨t i, hSA (htS i), dvd_mul_of_dvd_right hti q, fun p hp hpn => ?_⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      rcases (Nat.Prime.dvd_mul hpp).1 (Nat.dvd_of_mem_primeFactors hp) with hpq | hpu
      · have := prime_le_half_of_dvd hN1 hN2 hpp (hpq.trans hqF)
        omega
      · exact hti' p (Nat.mem_primeFactors.2 ⟨hpp, hpu, hu0⟩) hpn

/-- The count from `near_ordinary` in the base case `β ≤ L^{-1/3}`. -/
theorem base_count {C C₀ : ℝ} {n D y : ℕ} (hC₀ : 0 < C₀) (hn : 1 ≤ n) (hyD : y < D)
    (hL : 1 ≤ Real.log n)
    (hβ : Real.log D / (C₀ * n * Real.log n) ≤ Real.log n ^ (-(1 / 3 : ℝ))) :
    (⌊C * (1 + Real.log (1 + y) / n) * Real.log n * Real.log (Real.log n)⌋₊ : ℝ) ≤
      max C 0 * (1 + 3 * C₀) * Real.log n ^ 2 := by
  set L := Real.log n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  set a := Real.log (1 + y) / n with ha
  set ρ := L ^ (-(1 / 3 : ℝ)) with hρ
  set σ := L ^ (1 / 3 : ℝ) with hσ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hL0 _
  have hρσ : ρ * σ = 1 := by
    rw [hρ, Real.rpow_neg hL0.le, ← hσ, inv_mul_cancel₀ hσ0.ne']
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hL0 _
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hy1 : (1 : ℝ) ≤ 1 + y := by linarith [(Nat.cast_nonneg y : (0 : ℝ) ≤ y)]
  have ha0 : 0 ≤ a := div_nonneg (Real.log_nonneg hy1) hn0.le
  have haD : a ≤ C₀ * L * ρ := by
    have h1 : Real.log (1 + y) ≤ Real.log D := by
      apply Real.log_le_log (by linarith)
      have : ((y + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast hyD
      push_cast at this; linarith
    have h2 : Real.log D ≤ ρ * (C₀ * n * L) := by
      rwa [div_le_iff₀ (by positivity)] at hβ
    rw [ha, div_le_iff₀ hn0]
    nlinarith
  set lL := Real.log L with hlL
  have hlL0 : 0 ≤ lL := Real.log_nonneg hL
  have hlLL : lL ≤ L := by linarith [Real.log_le_sub_one_of_pos hL0]
  have hlLσ : lL ≤ 3 * σ := by
    have := Real.log_le_rpow_div hL0.le (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [← hσ] at this
    linarith
  have hY : (1 + a) * L * lL ≤ (1 + 3 * C₀) * L ^ 2 := by
    have h1 : L * lL ≤ L * L := mul_le_mul_of_nonneg_left hlLL hL0.le
    have h2 : a * (L * lL) ≤ (C₀ * L * ρ) * (L * lL) :=
      mul_le_mul_of_nonneg_right haD (by positivity)
    have h3 : (C₀ * L * ρ) * (L * lL) ≤ (C₀ * L * ρ) * (L * (3 * σ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlLσ hL0.le) (by positivity)
    have h4 : (C₀ * L * ρ) * (L * (3 * σ)) = 3 * C₀ * L ^ 2 * (ρ * σ) := by ring
    rw [hρσ] at h4
    nlinarith
  have hY0 : 0 ≤ (1 + a) * L * lL := by positivity
  set X := C * (1 + a) * L * lL with hX
  have hXle : X ≤ max C 0 * ((1 + a) * L * lL) := by
    rw [hX]
    have := mul_le_mul_of_nonneg_right (le_max_left C 0) hY0
    linarith
  have hfl : (⌊X⌋₊ : ℝ) ≤ max C 0 * ((1 + a) * L * lL) := by
    rcases le_or_gt 0 X with hX0 | hX0
    · exact (Nat.floor_le hX0).trans hXle
    · rw [Nat.floor_of_nonpos hX0.le, Nat.cast_zero]
      exact mul_nonneg (le_max_right C 0) hY0
  calc (⌊X⌋₊ : ℝ) ≤ max C 0 * ((1 + a) * L * lL) := hfl
    _ ≤ max C 0 * ((1 + 3 * C₀) * L ^ 2) := mul_le_mul_of_nonneg_left hY (le_max_right C 0)
    _ = max C 0 * (1 + 3 * C₀) * L ^ 2 := by ring

/-- Base case: `near_ordinary` represents `r % D` by divisors of `D P₀`. -/
theorem base {C C₀ : ℝ} {n N D : ℕ} (Avail : Finset ℕ) (hC₀ : 0 < C₀)
    (hnear : ∀ A : ℕ, A ∣ n.factorial → ∀ y < A, SumDiv (A * primorial (n / 4)) y
      ⌊C * (1 + Real.log (1 + y) / n) * Real.log n * Real.log (Real.log n)⌋₊)
    (hN1 : primorial n ∣ N) (hN2 : N ∣ n.factorial) (hD : D ∣ N / primorial n)
    (hn : 1 ≤ n) (hL : 1 ≤ Real.log n)
    (hβ : Real.log D / (C₀ * n * Real.log n) ≤ Real.log n ^ (-(1 / 3 : ℝ))) (r : ℕ) :
    Rep n N D Avail (max C 0 * (1 + 3 * C₀) * Real.log n ^ 2) r := by
  have hN0 : N ≠ 0 := fun h => Nat.factorial_ne_zero n (zero_dvd_iff.1 (h ▸ hN2))
  have hFN : N / primorial n * primorial n = N := Nat.div_mul_cancel hN1
  have hF0 : N / primorial n ≠ 0 := fun h => hN0 (by rw [← hFN, h, zero_mul])
  have hD0 : 0 < D := Nat.pos_of_ne_zero fun h => hF0 (zero_dvd_iff.1 (h ▸ hD))
  have hDn : D ∣ n.factorial := (hD.trans (Nat.div_dvd_of_dvd hN1)).trans hN2
  have hy : r % D < D := Nat.mod_lt r hD0
  obtain ⟨Bs, hBsub, hBsum, hBcard⟩ := hnear D hDn (r % D) hy
  have hDPN : D * primorial (n / 4) ∣ N := by
    rw [← hFN]
    exact mul_dvd_mul hD (primorial_dvd_primorial (Nat.div_le_self n 4))
  refine ⟨Bs, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact Nat.mem_divisors.2 ⟨(Nat.dvd_of_mem_divisors (hBsub hu)).trans hDPN, hN0⟩
  · rw [hBsum]; exact Nat.mod_modEq r D
  · rw [hBsum]
    have h1 : ((r % D : ℕ) : ℝ) ≤ D := by exact_mod_cast hy.le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * bigT n) :=
      Real.one_le_exp (by unfold bigT; positivity)
    nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  · exact (by exact_mod_cast hBcard : (Bs.card : ℝ) ≤ _).trans
      (base_count hC₀ hn hy hL hβ)
  · intro u hu
    refine Or.inl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors (hBsub hu))
    rcases (Nat.Prime.dvd_mul hpp).1 hpd with hpD | hpP
    · exact prime_le_half_of_dvd hN1 hN2 hpp (hpD.trans hD)
    · have := hpp.dvd_primorial_iff.1 hpP
      omega


/-- `β(D) = log D / (C₀ n log n)`. -/
noncomputable def bet (C₀ : ℝ) (n D : ℕ) : ℝ := Real.log D / (C₀ * n * Real.log n)

/-- The terms added at one step are paid for by the decrease of `Φ(β)`. -/
theorem count_step {C₀ C₄ L β β' : ℝ} (hC₀ : 0 < C₀) (hL : 0 < L) (hβ' : 0 ≤ β')
    (hβ1 : β ≤ 1) (hgap : β' ≤ β - 1 / (8000000 * C₀ * L)) :
    C₄ * L * Real.log (2 / β) ≤ 8000000 * C₀ * max C₄ 0 * L ^ 2 * (Phi β - Phi β') := by
  have hδ : 0 < 1 / (8000000 * C₀ * L) := by positivity
  have hβ0 : 0 < β := by linarith
  have hlog : 0 ≤ Real.log (2 / β) :=
    Real.log_nonneg (by rw [le_div_iff₀ hβ0]; linarith)
  have h1 := phi_sub_ge hβ' (by linarith : β' ≤ β)
  have h2 : 1 / (8000000 * C₀ * L) * Real.log (2 / β) ≤ Phi β - Phi β' :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hlog) h1
  have hK : 0 ≤ 8000000 * C₀ * max C₄ 0 * L ^ 2 := by
    have := le_max_right C₄ 0
    positivity
  have h3 : 8000000 * C₀ * max C₄ 0 * L ^ 2 * (1 / (8000000 * C₀ * L) * Real.log (2 / β)) =
      max C₄ 0 * L * Real.log (2 / β) := by
    field_simp
  have h4 := mul_le_mul_of_nonneg_left h2 hK
  rw [h3] at h4
  have h5 : C₄ * L * Real.log (2 / β) ≤ max C₄ 0 * L * Real.log (2 / β) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le) hlog
  linarith


/-- The conclusion of `cosetsums` for fixed `C₄` and `n`. -/
def CosetProp (C₄ : ℝ) (n : ℕ) : Prop := ∀ β : ℝ,
    Real.log n ^ (-(1 / 3 : ℝ)) ≤ β → β ≤ 1 →
    ∀ B : ℕ, B ∣ n.factorial → bigT n / 2 ≤ Real.log B → Real.log B ≤ bigT n →
    (∀ p ∈ B.primeFactors, (n : ℝ) ^ β ≤ p ∧ p ≤ n / 4) →
    ∀ t : Fin 20 → ℕ, Function.Injective t → (∀ i, (t i).Prime ∧ n / 2 < t i ∧ t i ≤ n) →
    ∃ U M a : ℕ, 0 < U ∧ U * M ∣ B ∧ bigT n / 8 ≤ Real.log M ∧
      ∃ Sig : Finset ℕ,
        (∀ z ∈ Sig, (z : ℝ) ≤ Real.exp (2 * bigT n) ∧
          ∃ Zz : Finset ℕ, Zz ⊆ (primorial n).divisors ∧ ∑ u ∈ Zz, u = z ∧
            (Zz.card : ℝ) ≤ C₄ * Real.log n * Real.log (2 / β) ∧
            ∀ u ∈ Zz, ∃ i, t i ∣ u ∧ ∀ p ∈ u.primeFactors, n / 2 < p → p = t i) ∧
        ∀ r : ℕ, r ≡ a [MOD U] → ∃ z ∈ Sig, z ≡ r [MOD U * M]

/-- The inductive claim for the modulus `D`. -/
def Claim (C₀ K₁ K₂ : ℝ) (n N D : ℕ) : Prop :=
  ∀ Avail : Finset ℕ, Avail ⊆ primesIoc (n / 2) n →
    20 * (8 * Real.log D / bigT n + 1) ≤ (Avail.card : ℝ) →
    ∀ r, Rep n N D Avail (K₁ * Real.log n ^ 2 * Phi (bet C₀ n D) + K₂ * Real.log n ^ 2) r

/-- `log D ≤ n log n` for `D ∣ n!`. -/
theorem log_le_of_dvd_factorial {n D : ℕ} (hD : D ∣ n.factorial) :
    Real.log D ≤ n * Real.log n := by
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD (Nat.factorial_pos n)
  have h1 : D ≤ n ^ n := (Nat.le_of_dvd (Nat.factorial_pos n) hD).trans (Nat.factorial_le_pow n)
  have h2 : (D : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast h1
  calc Real.log D ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log (by exact_mod_cast hD0) h2
    _ = n * Real.log n := Real.log_pow n n

/-- Inductive step: `log D > C₀ n L^{2/3}`, i.e. `β(D) > L^{-1/3}`. -/
theorem step {C C₀ C₄ K₂ : ℝ} (hC : ∀ u : ℕ, 2 ≤ u →
      ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) ≤ C * Real.log u)
    (hC₀ : 2 * |C| + 32 ≤ C₀) {n N D : ℕ} (hcos : CosetProp C₄ n) (hn : 16 ≤ n)
    (hL : 1 ≤ Real.log n) (hLT : Real.log n ≤ bigT n / 2)
    (hN1 : primorial n ∣ N) (hN2 : N ∣ n.factorial) (hD : D ∣ N / primorial n)
    (hβ : Real.log n ^ (-(1 / 3 : ℝ)) < bet C₀ n D)
    (ih : ∀ D' < D, D' ∣ N / primorial n → Claim C₀ (8000000 * C₀ * max C₄ 0) K₂ n N D') :
    Claim C₀ (8000000 * C₀ * max C₄ 0) K₂ n N D := by
  have hN0 : N ≠ 0 := fun h => Nat.factorial_ne_zero n (zero_dvd_iff.1 (h ▸ hN2))
  have hFN : N / primorial n * primorial n = N := Nat.div_mul_cancel hN1
  have hF0 : N / primorial n ≠ 0 := fun h => hN0 (by rw [← hFN, h, zero_mul])
  have hD0 : 0 < D := Nat.pos_of_ne_zero fun h => hF0 (zero_dvd_iff.1 (h ▸ hD))
  have hDn : D ∣ n.factorial := (hD.trans (Nat.div_dvd_of_dvd hN1)).trans hN2
  set L := Real.log n with hLdef
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC₀pos : 0 < C₀ := by linarith [abs_nonneg C]
  have hden : 0 < C₀ * n * L := by positivity
  set β := bet C₀ n D with hβdef
  have hβD : β * (C₀ * n * L) = Real.log D := div_mul_cancel₀ _ hden.ne'
  set ρ := L ^ (-(1 / 3 : ℝ)) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hL0 _
  have hβpos : 0 < β := lt_trans hρ0 hβ
  have hρL : 1 ≤ ρ * L := by
    have hσ0 : 0 < L ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hρσ : ρ * L ^ (1 / 3 : ℝ) = 1 := by
      rw [hρ, Real.rpow_neg hL0.le, inv_mul_cancel₀ hσ0.ne']
    have hσL : L ^ (1 / 3 : ℝ) ≤ L := by
      have := Real.rpow_le_rpow_of_exponent_le hL (show (1 / 3 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    rw [← hρσ]
    exact mul_le_mul_of_nonneg_left hσL hρ0.le
  have hDbig : 32 * n ≤ Real.log D := by
    rw [← hβD]
    have h1 : ρ * (C₀ * n * L) ≤ β * (C₀ * n * L) := mul_le_mul_of_nonneg_right hβ.le hden.le
    have h2 : ρ * (C₀ * n * L) = C₀ * n * (ρ * L) := by ring
    have h3 : C₀ * n * 1 ≤ C₀ * n * (ρ * L) := mul_le_mul_of_nonneg_left hρL (by positivity)
    have h4 : 32 * (n : ℝ) ≤ C₀ * n :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) hn0.le
    linarith
  have hβ1 : β ≤ 1 := by
    rw [hβdef, bet, div_le_one hden]
    have := log_le_of_dvd_factorial hDn
    have h2 : (n : ℝ) * L ≤ C₀ * n * L := by
      have : 0 ≤ (n : ℝ) * L := by positivity
      have := mul_le_mul_of_nonneg_right (show 1 ≤ C₀ by linarith [abs_nonneg C]) this
      linarith
    linarith
  obtain ⟨B, hBD, hB1, hB2, hB3⟩ := exists_B hC hC₀ hn hLT hDn hβpos.le hβD hDbig
  intro Avail hAvail hcard r
  have hT : bigT n = n / 1000000 := rfl
  have hTpos : 0 < bigT n := by rw [hT]; positivity
  have hlogD0 : 0 ≤ Real.log D := by linarith
  have h20 : 20 ≤ Avail.card := by
    have : (20 : ℝ) ≤ Avail.card := by
      have : 0 ≤ 8 * Real.log D / bigT n := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨S, hSA, hS20⟩ := Finset.exists_subset_card_eq h20
  set t : Fin 20 → ℕ := fun i => S.orderEmbOfFin hS20 i with ht_def
  have htS : ∀ i, t i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS20 i
  have htinj : Function.Injective t := (S.orderEmbOfFin hS20).injective
  have htp : ∀ i, (t i).Prime ∧ n / 2 < t i ∧ t i ≤ n := fun i => by
    have := mem_primesIoc.1 (hAvail (hSA (htS i)))
    exact ⟨this.2.2, this.1, this.2.1⟩
  obtain ⟨U, M, a, hU0, hUM, hM, Sig, hSig, hcover⟩ :=
    hcos β hβ.le hβ1 B (hBD.trans hDn) hB1 hB2 hB3 t htinj htp
  have hMD : M ∣ D := (dvd_mul_left M U).trans (hUM.trans hBD)
  have hM2 : 2 ≤ M := by
    by_contra h
    have hT8 : 0 < bigT n / 8 := by positivity
    interval_cases M <;> simp at hM <;> linarith
  set D' := D / M with hD'def
  have hDD' : D = D' * M := (Nat.div_mul_cancel hMD).symm
  have hD'0 : 0 < D' := Nat.div_pos (Nat.le_of_dvd hD0 hMD) (by omega)
  have hUD' : U ∣ D' := by
    have : U * M ∣ D' * M := hDD' ▸ hUM.trans hBD
    exact Nat.dvd_of_mul_dvd_mul_right (by omega) this
  have hD'lt : D' < D := by rw [hDD']; nlinarith
  have hD'F : D' ∣ N / primorial n := (Nat.div_dvd_of_dvd hMD).trans hD
  have hlogD' : Real.log D' + Real.log M = Real.log D := by
    rw [← Real.log_mul (by exact_mod_cast hD'0.ne') (by exact_mod_cast (by omega : M ≠ 0)),
      hDD', Nat.cast_mul]
  have hlogD'0 : 0 ≤ Real.log D' := Real.log_nonneg (by exact_mod_cast hD'0)
  have hcard' : 20 * (8 * Real.log D' / bigT n + 1) ≤ ((Avail \ S).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hSA, hS20, Nat.cast_sub h20]
    have h1 : 8 * Real.log D' / bigT n ≤ 8 * Real.log D / bigT n - 1 := by
      rw [div_le_iff₀ hTpos, sub_mul, div_mul_cancel₀ _ hTpos.ne']
      linarith
    push_cast
    linarith
  have hrec := ih D' hD'lt hD'F (Avail \ S) (sdiff_subset.trans hAvail) hcard'
  have hglue := glue hN1 hN2 hD hDD' hM2 hD'0 hUD' hU0 hAvail hSA htS Sig hSig hcover hrec r
  refine hglue.mono ?_
  have hβ'0 : 0 ≤ bet C₀ n D' := div_nonneg hlogD'0 hden.le
  have hgap : bet C₀ n D' ≤ β - 1 / (8000000 * C₀ * L) := by
    have h1 : bet C₀ n D' = Real.log D' / (C₀ * n * L) := rfl
    have h2 : 1 / (8000000 * C₀ * L) = (bigT n / 8) / (C₀ * n * L) := by
      rw [hT]; field_simp; ring
    rw [h1, h2, hβdef, bet, ← sub_div, div_le_div_iff_of_pos_right hden]
    linarith
  have := count_step (C₄ := C₄) hC₀pos hL0 hβ'0 hβ1 hgap
  nlinarith

/-- There are enough primes in `(n/2, n]` for all steps. -/
theorem card_primes_enough {n D₀ : ℕ} (hD : D₀ ∣ n.factorial) (hL : 1 ≤ Real.log n)
    (hsq : Real.log n ^ 2 ≤ 1 / 2000000000 * n)
    (hcard : (1 - 1 / 2 : ℝ) * n / (4 * Real.log n) ≤ ((primesIoc (n / 2) n).card : ℝ)) :
    20 * (8 * Real.log D₀ / bigT n + 1) ≤ ((primesIoc (n / 2) n).card : ℝ) := by
  set L := Real.log n with hLdef
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [hLdef, h] at hL; simp at hL; linarith
    · exact_mod_cast h
  have hT : bigT n = n / 1000000 := rfl
  have hTpos : 0 < bigT n := by rw [hT]; positivity
  have h1 : 8 * Real.log D₀ / bigT n ≤ 8000000 * L := by
    rw [div_le_iff₀ hTpos, hT]
    have := log_le_of_dvd_factorial hD
    nlinarith
  have h2 : 20 * (8000000 * L + 1) ≤ (1 - 1 / 2 : ℝ) * n / (4 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have : L ≤ L ^ 2 := by nlinarith
    nlinarith
  linarith

end RepresentativesAux

open RepresentativesAux in
/-- **Lemma 12**, without the condition on the size of the summands (see BLUEPRINT.md). For large
`n`, `n# ∣ N ∣ n!`, `D₀ ∣ N / n#` and every `r`, some `W ≡ r (mod D₀)` with `0 ≤ W ≤ D₀ e^{2T}`
is a sum of at most `C₅ L²` distinct divisors of `N`, where `L = log n` and `T = bigT n`. -/
theorem representatives : ∃ C₅ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ,
    primorial n ∣ N → N ∣ n.factorial → ∀ D₀ : ℕ, D₀ ∣ N / primorial n → ∀ r : ℕ,
    ∃ Zw : Finset ℕ, Zw ⊆ N.divisors ∧ (Zw.card : ℝ) ≤ C₅ * Real.log n ^ 2 ∧
      (∑ u ∈ Zw, u) ≡ r [MOD D₀] ∧ ((∑ u ∈ Zw, u : ℕ) : ℝ) ≤ D₀ * Real.exp (2 * bigT n) := by
  obtain ⟨Cn, nn, hnear⟩ := near_ordinary
  obtain ⟨C₄, nc, hcos⟩ := cosetsums
  obtain ⟨Cs, hCs⟩ := sum_log_div_pred_le
  obtain ⟨Xp, hXp⟩ := eventually_card_primesIoc_ge (1 / 2) 1 (by norm_num) (by norm_num)
  obtain ⟨X2, hX2⟩ := eventually_log_sq (c := 1 / 2000000000) (by norm_num)
  set C₀ := 2 * |Cs| + 32 with hC₀def
  set K₁ := 8000000 * C₀ * max C₄ 0 with hK₁def
  set K₂ := max Cn 0 * (1 + 3 * C₀) with hK₂def
  refine ⟨2 * K₁ + K₂, max (max (max nn nc) (max Xp X2)) 100,
    fun n hn N hN1 hN2 D₀ hD₀ r => ?_⟩
  have hnn : nn ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans
    (le_max_left _ _) hn)
  have hnc : nc ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans
    (le_max_left _ _) hn)
  have hnp : Xp ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans
    (le_max_left _ _) hn)
  have hn2 : X2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans
    (le_max_left _ _) hn)
  have hn100 : 100 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have : (100 : ℝ) ≤ n := by exact_mod_cast hn100
    linarith [Real.exp_one_lt_d9]
  have hsq := hX2 n hn2
  have hLT : Real.log n ≤ bigT n / 2 := by
    have hT : bigT n = n / 1000000 := rfl
    rw [hT]
    nlinarith
  have hC₀pos : 0 < C₀ := by rw [hC₀def]; positivity
  have hK₁ : 0 ≤ K₁ := by
    have := le_max_right C₄ 0
    rw [hK₁def]; positivity
  have hclaim : ∀ D, D ∣ N / primorial n → Claim C₀ K₁ K₂ n N D := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D ih =>
      intro hD
      by_cases hβ : bet C₀ n D ≤ Real.log n ^ (-(1 / 3 : ℝ))
      · intro Avail _ _ r
        refine (base Avail hC₀pos (hnear n hnn) hN1 hN2 hD (by omega) hL hβ r).mono ?_
        have hFN : N / primorial n * primorial n = N := Nat.div_mul_cancel hN1
        have hN0 : N ≠ 0 := fun h => Nat.factorial_ne_zero n (zero_dvd_iff.1 (h ▸ hN2))
        have hF0 : N / primorial n ≠ 0 := fun h => hN0 (by rw [← hFN, h, zero_mul])
        have hD0 : 0 < D := Nat.pos_of_ne_zero fun h => hF0 (zero_dvd_iff.1 (h ▸ hD))
        have hb0 : 0 ≤ bet C₀ n D :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast hD0)) (by positivity)
        have hb1 : bet C₀ n D ≤ 2 := by
          have : Real.log n ^ (-(1 / 3 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
          linarith
        have := phi_nonneg hb0 hb1
        have : 0 ≤ K₁ * Real.log n ^ 2 * Phi (bet C₀ n D) := by positivity
        linarith
      · exact step hCs le_rfl (hcos n hnc) (by omega) hL hLT hN1 hN2 hD (not_le.1 hβ)
          (fun D' hD' hD'F => ih D' hD' hD'F)
  have hD₀n : D₀ ∣ n.factorial := (hD₀.trans (Nat.div_dvd_of_dvd hN1)).trans hN2
  have hcardP : 20 * (8 * Real.log D₀ / bigT n + 1) ≤ ((primesIoc (n / 2) n).card : ℝ) := by
    have h := hXp n hnp
    rw [floor_half, show ⌊(1 : ℝ) * n⌋₊ = n by simp] at h
    exact card_primes_enough hD₀n hL hsq h
  obtain ⟨Zw, hsub, hmod, hsum, hcard, -⟩ :=
    hclaim D₀ hD₀ (primesIoc (n / 2) n) subset_rfl hcardP r
  refine ⟨Zw, hsub, ?_, hmod, hsum⟩
  · have hFN : N / primorial n * primorial n = N := Nat.div_mul_cancel hN1
    have hN0 : N ≠ 0 := fun h => Nat.factorial_ne_zero n (zero_dvd_iff.1 (h ▸ hN2))
    have hF0 : N / primorial n ≠ 0 := fun h => hN0 (by rw [← hFN, h, zero_mul])
    have hD0 : 0 < D₀ := Nat.pos_of_ne_zero fun h => hF0 (zero_dvd_iff.1 (h ▸ hD₀))
    have hb0 : 0 ≤ bet C₀ n D₀ :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hD0)) (by positivity)
    have h2 := phi_le_two hb0
    have h3 : K₁ * Real.log n ^ 2 * Phi (bet C₀ n D₀) ≤ K₁ * Real.log n ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

end ShortSums
