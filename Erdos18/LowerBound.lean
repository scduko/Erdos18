/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Defs

/-!
# The lower bound $h(n!) \gg (\log n)^2$ (counting part)

If every $1 ≤ m ≤ N$ is a sum of at most $h$ distinct divisors of $N$, adjoining zeros gives
$N ≤ (1 + τ(N))^h$. For $N = n!$ we have $\log n! ≥ n \log n - n$, and
$\log τ(n!) = \sum_{p ≤ n} \log(1 + v_p(n!)) ≪ n / \log n$, since $v_p(n!) ≤ n/(p-1)$
(sum over dyadic blocks of primes, using Chebyshev's bound $θ(y) ≤ y \log 4$).
-/

@[expose] public section

open Filter Real

namespace ShortSums

namespace LowerBoundAux

open Finset

/-- Sums of at most `h` elements of a finset `D` take at most `(#D + 1) ^ h` values. -/
theorem exists_sums_finset (D : Finset ℕ) (h : ℕ) : ∃ T : Finset ℕ,
    T.card ≤ (D.card + 1) ^ h ∧ ∀ B ⊆ D, B.card ≤ h → ∑ b ∈ B, b ∈ T := by
  induction h with
  | zero =>
    refine ⟨{0}, by simp, fun B _ hB => ?_⟩
    rw [Nat.le_zero, Finset.card_eq_zero] at hB
    simp [hB]
  | succ h ih =>
    obtain ⟨T, hT, hTmem⟩ := ih
    refine ⟨(T ×ˢ insert 0 D).image (fun x => x.1 + x.2), ?_, fun B hBD hB => ?_⟩
    · calc _ ≤ (T ×ˢ insert 0 D).card := card_image_le
        _ = T.card * (insert 0 D).card := card_product _ _
        _ ≤ (D.card + 1) ^ h * (D.card + 1) := Nat.mul_le_mul hT (card_insert_le _ _)
        _ = _ := (pow_succ _ _).symm
    · rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · exact mem_image.mpr ⟨(0, 0), mem_product.mpr
          ⟨hTmem ∅ (empty_subset _) (by simp), mem_insert_self _ _⟩, by simp⟩
      · refine mem_image.mpr ⟨(∑ x ∈ B.erase b, x, b), mem_product.mpr
          ⟨hTmem _ ((erase_subset _ _).trans hBD) ?_, mem_insert_of_mem (hBD hb)⟩, ?_⟩
        · rw [card_erase_of_mem hb]; omega
        · exact sum_erase_add _ _ hb

/-- `v + 1 ≤ 2 ^ #{k < K | 2 ^ k ≤ v}` when `v < 2 ^ K`. -/
theorem succ_le_two_pow_card (v K : ℕ) (hv : v < 2 ^ K) :
    v + 1 ≤ 2 ^ ((range K).filter (fun k => 2 ^ k ≤ v)).card := by
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · simp
  · have hlog : Nat.log 2 v < K := Nat.log_lt_of_lt_pow hv0.ne' hv
    have : (range K).filter (fun k => 2 ^ k ≤ v) = range (Nat.log 2 v + 1) := by
      ext k
      simp only [mem_filter, mem_range]
      rw [← Nat.le_log_iff_pow_le (by norm_num) hv0.ne']
      omega
    rw [this, card_range]
    exact Nat.lt_pow_succ_log_self (by norm_num) v

theorem log_succ_le (v K : ℕ) (hv : v < 2 ^ K) :
    Real.log (v + 1) ≤ Real.log 2 * ∑ k ∈ range K, if 2 ^ k ≤ v then (1 : ℝ) else 0 := by
  rw [sum_boole]
  have h : ((v : ℝ) + 1) ≤ (2 : ℝ) ^ ((range K).filter (fun k => 2 ^ k ≤ v)).card := by
    exact_mod_cast succ_le_two_pow_card v K hv
  calc Real.log (v + 1) ≤ Real.log ((2 : ℝ) ^ ((range K).filter (fun k => 2 ^ k ≤ v)).card) :=
        Real.log_le_log (by positivity) h
    _ = _ := by rw [Real.log_pow, mul_comm]

/-- A prime `p` with `2 ^ k ≤ v_p(n!)` satisfies `p ≤ 2n / 2^k`. -/
theorem le_of_two_pow_le_factorization {n p k : ℕ} (hp : p.Prime)
    (hk : 2 ^ k ≤ (n.factorial).factorization p) : p ≤ 2 * n / 2 ^ k := by
  have h1 := Nat.factorization_factorial_le_div_pred hp n
  have h2 : (p - 1) * 2 ^ k ≤ n := by
    calc (p - 1) * 2 ^ k ≤ (p - 1) * (n / (p - 1)) := Nat.mul_le_mul_left _ (hk.trans h1)
      _ ≤ n := Nat.mul_div_le n (p - 1)
  have h3 : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
  rw [Nat.le_div_iff_mul_le (by positivity)]
  calc p * 2 ^ k ≤ 2 * (p - 1) * 2 ^ k := Nat.mul_le_mul_right _ h3
    _ = 2 * ((p - 1) * 2 ^ k) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left _ h2

/-- `∑_{p ∣ n!} log p · log (v_p(n!) + 1) ≤ 4 log 2 log 4 · n`. -/
theorem sum_log_mul_log_le (n : ℕ) :
    ∑ p ∈ n.factorial.primeFactors,
        Real.log p * Real.log ((n.factorial).factorization p + 1) ≤
      4 * Real.log 2 * Real.log 4 * n := by
  set P := n.factorial.primeFactors
  set v := fun p => (n.factorial).factorization p with hvdef
  have hv : ∀ p ∈ P, v p < 2 ^ n := fun p hp =>
    ((Nat.factorization_factorial_le_div_pred (Nat.prime_of_mem_primeFactors hp) n).trans
      (Nat.div_le_self _ _)).trans_lt Nat.lt_two_pow_self
  have hinner : ∀ k, ∑ p ∈ P.filter (fun p => 2 ^ k ≤ v p), Real.log p ≤
      Real.log 4 * (2 * n / 2 ^ k) := by
    intro k
    calc ∑ p ∈ P.filter (fun p => 2 ^ k ≤ v p), Real.log p
        ≤ ∑ p ∈ Nat.primesLE (2 * n / 2 ^ k), Real.log p := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
            (fun p _ _ => Real.log_natCast_nonneg p)
          rw [mem_filter] at hp
          have hpp := Nat.prime_of_mem_primeFactors hp.1
          exact Nat.mem_primesLE.mpr ⟨le_of_two_pow_le_factorization hpp hp.2, hpp⟩
      _ = Chebyshev.theta ((2 * n / 2 ^ k : ℕ) : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ Real.log 4 * ((2 * n / 2 ^ k : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ Real.log 4 * (2 * n / 2 ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
          calc ((2 * n / 2 ^ k : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
                Nat.cast_div_le
            _ = _ := by push_cast; ring
  have hgeom : ∑ k ∈ range n, (2 * (n : ℝ) / 2 ^ k) ≤ 4 * n := by
    have := sum_geometric_two_le n
    calc ∑ k ∈ range n, (2 * (n : ℝ) / 2 ^ k) = 2 * n * ∑ k ∈ range n, (1 / 2 : ℝ) ^ k := by
          rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; rw [one_div_pow]; ring
      _ ≤ 2 * n * 2 := by gcongr
      _ = 4 * n := by ring
  calc ∑ p ∈ P, Real.log p * Real.log (v p + 1)
      ≤ ∑ p ∈ P, Real.log p *
          (Real.log 2 * ∑ k ∈ range n, if 2 ^ k ≤ v p then (1 : ℝ) else 0) :=
        sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (log_succ_le _ _ (hv p hp))
          (Real.log_natCast_nonneg _)
    _ = Real.log 2 * ∑ p ∈ P, ∑ k ∈ range n, if 2 ^ k ≤ v p then Real.log p else 0 := by
        simp only [mul_sum]
        refine sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
    _ = Real.log 2 * ∑ k ∈ range n, ∑ p ∈ P.filter (fun p => 2 ^ k ≤ v p), Real.log p := by
        rw [sum_comm]
        simp_rw [sum_filter]
    _ ≤ Real.log 2 * ∑ k ∈ range n, Real.log 4 * (2 * n / 2 ^ k) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hinner k)
          (Real.log_nonneg (by norm_num))
    _ ≤ Real.log 2 * (Real.log 4 * (4 * n)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom
          (Real.log_nonneg (by norm_num))) (Real.log_nonneg (by norm_num))
    _ = 4 * Real.log 2 * Real.log 4 * n := by ring

/-- `(log x)² ≤ 16 √x` for `x ≥ 1`. -/
theorem log_sq_le_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 16 * √x := by
  set s := √(√x) with hsdef
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx)
  have hlog : Real.log x = 4 * Real.log s := by
    rw [hsdef, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by linarith)]; ring
  have hls : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hls0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hss : s ^ 2 = √x := Real.sq_sqrt (Real.sqrt_nonneg _)
  rw [hlog, ← hss]
  nlinarith

/-- `log n · ∑_{p ∣ n!} log (v_p(n!) + 1) ≤ C n`. -/
theorem log_mul_sum_log_le (n : ℕ) (hn : 2 ≤ n) :
    Real.log n * ∑ p ∈ n.factorial.primeFactors,
        Real.log ((n.factorial).factorization p + 1) ≤
      (8 * Real.log 2 * Real.log 4 + 32) * n := by
  set P := n.factorial.primeFactors
  set v := fun p => (n.factorial).factorization p with hvdef
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hvle : ∀ p ∈ P, Real.log (v p + 1) ≤ 2 * Real.log n := by
    intro p hp
    have h1 : v p ≤ n :=
      (Nat.factorization_factorial_le_div_pred (Nat.prime_of_mem_primeFactors hp) n).trans
        (Nat.div_le_self _ _)
    have h2 : ((v p : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
      have : (v p : ℝ) ≤ n := by exact_mod_cast h1
      nlinarith
    calc Real.log (v p + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) h2
      _ = 2 * Real.log n := by rw [Real.log_pow]; push_cast; ring
  have hpt : ∀ p ∈ P, Real.log n * Real.log (v p + 1) ≤
      2 * (Real.log p * Real.log (v p + 1)) +
        if p * p ≤ n then 2 * Real.log n ^ 2 else 0 := by
    intro p hp
    have hv0 : 0 ≤ Real.log (v p + 1) := Real.log_nonneg (by linarith [(v p).cast_nonneg (α := ℝ)])
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hL0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    split_ifs with hpp
    · have := hvle p hp
      nlinarith [mul_nonneg hlp hv0]
    · push Not at hpp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have : Real.log n ≤ 2 * Real.log p := by
        calc Real.log n ≤ Real.log ((p : ℝ) * p) :=
              Real.log_le_log hn0 (by exact_mod_cast hpp.le)
          _ = 2 * Real.log p := by rw [Real.log_mul hp0.ne' hp0.ne']; ring
      nlinarith
  have hcount : ((P.filter (fun p => p * p ≤ n)).card : ℝ) ≤ √n := by
    refine le_trans ?_ Real.nat_sqrt_le_real_sqrt
    have : (P.filter (fun p => p * p ≤ n)) ⊆ Icc 1 (Nat.sqrt n) := by
      intro p hp
      rw [mem_filter] at hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp.1).one_lt.le, Nat.le_sqrt.mpr hp.2⟩
    exact_mod_cast (card_le_card this).trans (by simp)
  have hA := sum_log_mul_log_le n
  have hsq := log_sq_le_sqrt (x := n) (by linarith)
  have hsqrt : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  calc Real.log n * ∑ p ∈ P, Real.log (v p + 1)
      = ∑ p ∈ P, Real.log n * Real.log (v p + 1) := mul_sum _ _ _
    _ ≤ ∑ p ∈ P, (2 * (Real.log p * Real.log (v p + 1)) +
          if p * p ≤ n then 2 * Real.log n ^ 2 else 0) := sum_le_sum hpt
    _ = 2 * ∑ p ∈ P, Real.log p * Real.log (v p + 1) +
          (P.filter (fun p => p * p ≤ n)).card * (2 * Real.log n ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 2 * (4 * Real.log 2 * Real.log 4 * n) + √n * (2 * (16 * √n)) := by
        gcongr
    _ = _ := by linear_combination 32 * hsqrt

/-- `n log n - n ≤ log n!`. -/
theorem log_factorial_ge (n : ℕ) : n * Real.log n - n ≤ Real.log (n.factorial) := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith

end LowerBoundAux

/-- Counting: if every $1 ≤ m ≤ N$ is a sum of at most $h$ distinct divisors of $N$, then
$N ≤ (τ(N) + 1)^h$. -/
theorem le_pow_of_forall_sumDiv {N h : ℕ} (hN : ∀ m, 1 ≤ m → m ≤ N → SumDiv N m h) :
    N ≤ (N.divisors.card + 1) ^ h := by
  obtain ⟨T, hT, hmem⟩ := LowerBoundAux.exists_sums_finset N.divisors h
  calc N = (Finset.Icc 1 N).card := by simp
    _ ≤ T.card := Finset.card_le_card fun m hm => by
        rw [Finset.mem_Icc] at hm
        obtain ⟨B, hB, hsum, hcard⟩ := hN m hm.1 hm.2
        exact hsum ▸ hmem B hB hcard
    _ ≤ _ := hT

/-- `log (τ(n!) + 1) ≪ n / log n` for `n ≥ 2`. -/
theorem log_card_divisors_factorial_le : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    Real.log (n.factorial.divisors.card + 1) ≤ C * n / Real.log n := by
  refine ⟨8 * Real.log 2 * Real.log 4 + 33, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log n := Real.log_pos hn1
  rw [le_div_iff₀ hL]
  set P := n.factorial.primeFactors
  have hτ : ((n.factorial.divisors.card : ℕ) : ℝ) =
      ∏ p ∈ P, (((n.factorial).factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors (Nat.factorial_ne_zero n)]; push_cast; rfl
  have hlogτ : Real.log (n.factorial.divisors.card : ℝ) =
      ∑ p ∈ P, Real.log (((n.factorial).factorization p : ℝ) + 1) := by
    rw [hτ, Real.log_prod]; intro p _; positivity
  have hτ1 : (1 : ℝ) ≤ n.factorial.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (Nat.factorial_ne_zero n))
  have h2 : Real.log ((n.factorial.divisors.card : ℝ) + 1) ≤
      Real.log 2 + Real.log (n.factorial.divisors.card : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hB := LowerBoundAux.log_mul_sum_log_le n hn
  rw [← hlogτ] at hB
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hLn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h2 hL.le
  have h4 : Real.log 2 * Real.log n ≤ 1 * n :=
    mul_le_mul hlog2 hLn hL.le zero_le_one
  linarith

/-- **Lower bound, counting form.** If every `1 ≤ m ≤ n!` is a sum of at most `h` distinct
divisors of `n!`, then `h ≫ (log n)²`. -/
theorem sumDiv_factorial_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : ℕ,
    (∀ m, 1 ≤ m → m ≤ n.factorial → SumDiv n.factorial m h) → c * Real.log n ^ 2 ≤ h := by
  obtain ⟨C, hC⟩ := log_card_divisors_factorial_le
  set C' := max C 1 with hC'def
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * C'), by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 2] with n hn hL2 h hsum
  set τ := n.factorial.divisors.card
  have hpow : n.factorial ≤ (τ + 1) ^ h := le_pow_of_forall_sumDiv hsum
  have hx0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < Real.log n := by linarith
  have hlogN : Real.log n.factorial ≤ h * Real.log ((τ : ℝ) + 1) := by
    have : ((n.factorial : ℕ) : ℝ) ≤ ((τ : ℝ) + 1) ^ h := by exact_mod_cast hpow
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    calc Real.log n.factorial ≤ Real.log (((τ : ℝ) + 1) ^ h) := Real.log_le_log hf this
      _ = _ := Real.log_pow _ _
  have hτ : Real.log ((τ : ℝ) + 1) ≤ C' * n / Real.log n := by
    refine (hC n hn).trans ?_
    gcongr
    exact le_max_left _ _
  have hfac := LowerBoundAux.log_factorial_ge n
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have key : n * Real.log n - n ≤ h * (C' * n / Real.log n) :=
    hfac.trans (hlogN.trans (mul_le_mul_of_nonneg_left hτ hh0))
  have key2 : (Real.log n ^ 2 - Real.log n) * n ≤ (h * C') * n := by
    calc (Real.log n ^ 2 - Real.log n) * n = (n * Real.log n - n) * Real.log n := by ring
      _ ≤ h * (C' * n / Real.log n) * Real.log n := mul_le_mul_of_nonneg_right key hL.le
      _ = (h * C') * n := by field_simp
  have key3 := le_of_mul_le_mul_right key2 hx0
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hL2) hL.le]

end ShortSums
