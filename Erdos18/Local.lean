/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Cover
public import Erdos18.Greedy
public import Erdos18.Basic

/-!
# Proposition 2 (first part), with `a = 10⁻⁴`

For large `m`, every `0 ≤ y ≤ e^{m/10⁴}` is a sum of `O(log m log log m)` distinct divisors of
`(2m)#`.

Proof: for `y < m⁴`, greedy on `(m/2)#`. For `m⁴ ≤ y ≤ e^{am}`, take `x = n = m`, `C` the
squarefree integers up to `m/4` (`K = 20`, `le_mul_card_multSet`), and `Q` the longest initial
segment of the primes in `(m/2, m]` with `m³ ∏Q ≤ y`. Then `y < m⁴ ∏Q` and `1 ≤ k ≤ J/(8K)`.
`exists_family_full` (with `log(J/(2Kk)) ≥ log 4`, so `s ≪ log m log log m`) twice, with disjoint
primes `t ∈ (m, 2m]`, and `exists_sum_modEq` give `Z ≡ y (mod ∏Q)` with `Z ≤ m³ ∏Q ≤ y`; the
quotient `(y - Z)/∏Q < m⁴` is represented greedily by divisors of `(m/2)#` (`SumDiv.reduce`).
-/

@[expose] public section

open Finset Real

namespace ShortSums.LocalAux

/-- `log₂ u ≤ 8 log x` for `u ≤ x⁵`. -/
theorem natLog_two_le {u x : ℕ} (hx : 1 ≤ x) (hu : u ≤ x ^ 5) :
    (Nat.log 2 u : ℝ) ≤ 8 * Real.log x := by
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · simp; positivity
  have h1 : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 hu0.ne'
  have h2 : ((2 : ℝ) ^ Nat.log 2 u) ≤ (x : ℝ) ^ 5 := by exact_mod_cast h1.trans hu
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at h3
  have hl2 := Real.log_two_gt_d9
  have hn : (0 : ℝ) ≤ Nat.log 2 u := Nat.cast_nonneg _
  push_cast at h3
  nlinarith [mul_le_mul_of_nonneg_left hl2.le hn]

/-- `(log x)³ ≤ c x` for large `x`. -/
theorem eventually_log_cube {c : ℝ} (hc : 0 < c) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x → Real.log x ^ 3 ≤ c * x := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have h4 := (h.eventually (gt_mem_nhds hc)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h4
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨h5, h6⟩ := hX x hx
  simp only [Function.comp_apply, one_mul, add_zero] at h5
  have hx0 : (0 : ℝ) < x := by exact_mod_cast h6
  rw [div_lt_iff₀ hx0] at h5
  linarith

theorem three_le_log {x : ℕ} (hx : 160 ≤ x) : 3 ≤ Real.log x := by
  have hx' : (160 : ℝ) ≤ x := by exact_mod_cast hx
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [Real.exp_one_pow]; norm_num
  rw [h2]
  have h3 : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by
    gcongr
  linarith [show (2.7182818286 : ℝ) ^ 3 ≤ 160 by norm_num]

theorem one_le_log_log {x : ℕ} (hx : 160 ≤ x) : 1 ≤ Real.log (Real.log x) := by
  have h3 := three_le_log hx
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 := Real.exp_one_lt_d9
  linarith

theorem prime_ne_zero_of_mem {a b p : ℕ} (hp : p ∈ primesIoc a b) : p ≠ 0 :=
  (mem_primesIoc.mp hp).2.2.ne_zero

/-- The cap (2) for `C = multSet m` and a modulus `q ∈ (m/4, m]`: each class has at most one
element. -/
theorem cap_multSet {m q : ℕ} (hm : 160 ≤ m) (hq : m / 4 < q) (hqm : q ≤ m) (v : ZMod q) :
    q * ((multSet m).filter (fun c : ℕ => (c : ZMod q) = v)).card ≤ 20 * (multSet m).card := by
  have h1 : ((multSet m).filter (fun c : ℕ => (c : ZMod q) = v)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    have ha' := mem_multSet ha.1
    have hb' := mem_multSet hb.1
    have hab : (a : ZMod q) = b := ha.2.trans hb.2.symm
    rw [ZMod.natCast_eq_natCast_iff] at hab
    exact hab.eq_of_lt_of_lt (by omega) (by omega)
  have h2 : (m : ℝ) ≤ 20 * (multSet m).card := le_mul_card_multSet hm
  have h3 : m ≤ 20 * (multSet m).card := by exact_mod_cast h2
  calc q * _ ≤ q * 1 := Nat.mul_le_mul_left _ h1
    _ ≤ 20 * (multSet m).card := by omega

/-- `log (log J / log (J / (2Kk))) ≤ log L` when `8Kk ≤ J` and `log J ≤ L`. -/
theorem log_ratio_le {J K k : ℕ} {L : ℝ} (hJ : 8 * K * k ≤ J) (hK : 1 ≤ K) (hk : 1 ≤ k)
    (hJL : Real.log J ≤ L) :
    Real.log (Real.log J / Real.log (J / (2 * K * k))) ≤ Real.log L := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJr : (8 : ℝ) * K * k ≤ J := by exact_mod_cast hJ
  have hKk : (1 : ℝ) ≤ K * k := by nlinarith
  have hJ8 : (8 : ℝ) ≤ J := by nlinarith
  have h4 : (4 : ℝ) ≤ J / (2 * K * k) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hl4 : 1 < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  have hd : 1 < Real.log (J / (2 * K * k)) :=
    lt_of_lt_of_le hl4 (Real.log_le_log (by norm_num) h4)
  have hlJ : 0 < Real.log J := Real.log_pos (by linarith)
  have hr : Real.log J / Real.log (J / (2 * K * k)) ≤ L := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hr0 : 0 < Real.log J / Real.log (J / (2 * K * k)) := div_pos hlJ (by linarith)
  exact Real.log_le_log hr0 hr

/-- The choice of `Q`: the longest initial segment of the primes in `(m/2, m]` with
`m³ ∏ Q ≤ y`. -/
theorem exists_Q {m y : ℕ} (hm : 160 ≤ m)
    (hS1 : (m : ℝ) / 4 ≤ ∑ p ∈ primesIoc (m / 2) m, Real.log p)
    (hy : (y : ℝ) ≤ Real.exp (m / 10000)) (hy4 : m ^ 4 ≤ y) :
    ∃ Q : Finset ℕ, Q.Nonempty ∧ (∀ q ∈ Q, q.Prime ∧ m < 2 * q ∧ q ≤ m) ∧
      Q ⊆ primesIoc (m / 2) (2 * m) ∧ m ^ 3 * ∏ q ∈ Q, q ≤ y ∧ y < m ^ 4 * ∏ q ∈ Q, q ∧
      (Q.card : ℝ) * Real.log m ≤ m / 5000 := by
  have hmr : (160 : ℝ) ≤ m := by exact_mod_cast hm
  set h := m / 2 with hh
  have hhx : h ≤ m := Nat.div_le_self m 2
  set m' := Nat.findGreatest (fun m' => m ^ 3 * ∏ p ∈ primesIoc h m', p ≤ y) m with hm'
  have hPh : m ^ 3 * ∏ p ∈ primesIoc h h, p ≤ y := by
    have : primesIoc h h = ∅ := by
      ext p; simp only [mem_primesIoc, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.prod_empty, mul_one]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hy4
  have hhm : h ≤ m' := Nat.le_findGreatest hhx hPh
  have hPm : m ^ 3 * ∏ p ∈ primesIoc h m', p ≤ y :=
    Nat.findGreatest_spec (P := fun m' => m ^ 3 * ∏ p ∈ primesIoc h m', p ≤ y) hhx hPh
  have hmx : m' ≤ m := Nat.findGreatest_le m
  have hmx' : m' < m := by
    rcases hmx.lt_or_eq with h1 | h1
    · exact h1
    exfalso
    rw [h1] at hPm
    have hprod : Real.exp (m / 4) ≤ ((∏ p ∈ primesIoc h m, p : ℕ) : ℝ) := by
      rw [← Real.exp_log (Nat.cast_pos.mpr (prod_primesIoc_pos h m))]
      apply Real.exp_le_exp.mpr
      rw [log_prod_cast _ (fun p hp => prime_ne_zero_of_mem hp)]
      exact hS1
    have h2 : ((∏ p ∈ primesIoc h m, p : ℕ) : ℝ) ≤ y := by
      have : ∏ p ∈ primesIoc h m, p ≤ y :=
        le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hPm
      exact_mod_cast this
    have h3 : Real.exp (m / 10000) < Real.exp (m / 4) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hPm1 : ¬ (m ^ 3 * ∏ p ∈ primesIoc h (m' + 1), p ≤ y) :=
    Nat.findGreatest_is_greatest (P := fun m' => m ^ 3 * ∏ p ∈ primesIoc h m', p ≤ y)
      (by omega) hmx'
  set Q := primesIoc h m' with hQ
  set M := ∏ q ∈ Q, q with hM
  have hM0 : 0 < M := prod_primesIoc_pos h m'
  have hyM : y < m ^ 4 * M := by
    have h1 := prod_primesIoc_succ_le h m'
    have h2 : m ^ 3 * ((m' + 1) * M) ≤ m ^ 4 * M := by
      calc m ^ 3 * ((m' + 1) * M) = m ^ 3 * (m' + 1) * M := by ring
        _ ≤ m ^ 3 * m * M := by gcongr; omega
        _ = m ^ 4 * M := by ring
    push Not at hPm1
    calc y < m ^ 3 * ∏ p ∈ primesIoc h (m' + 1), p := hPm1
      _ ≤ m ^ 3 * ((m' + 1) * M) := Nat.mul_le_mul_left _ h1
      _ ≤ m ^ 4 * M := h2
  have hMy : M ≤ y := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hPm
  have hQne : Q.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have : M = 1 := by rw [hM, he, Finset.prod_empty]
    rw [this, mul_one] at hyM
    omega
  have hQmem : ∀ q ∈ Q, q.Prime ∧ m < 2 * q ∧ q ≤ m := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := mem_primesIoc.mp hq
    exact ⟨h3, by omega, by omega⟩
  have hQsub : Q ⊆ primesIoc h (2 * m) := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := mem_primesIoc.mp hq
    exact mem_primesIoc.mpr ⟨h1, by omega, h3⟩
  refine ⟨Q, hQne, hQmem, hQsub, hPm, hyM, ?_⟩
  have hlogM : Real.log M ≤ m / 10000 := by
    have h1 : (M : ℝ) ≤ y := by exact_mod_cast hMy
    have h2 := Real.log_le_log (by exact_mod_cast hM0) (h1.trans hy)
    rwa [Real.log_exp] at h2
  have hlog4 : 2 * Real.log 2 ≤ Real.log m := by
    have h1 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← h1]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hq : ∀ q ∈ Q, Real.log m / 2 ≤ Real.log q := by
    intro q hq
    have h1 := (hQmem q hq).2.1
    have h2 : (m : ℝ) / 2 ≤ q := by
      have : (m : ℝ) < 2 * q := by exact_mod_cast h1
      linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_div (by positivity) (by norm_num)] at h3
    linarith
  have hsum := Finset.card_nsmul_le_sum Q (fun q => Real.log q) _ hq
  rw [nsmul_eq_mul] at hsum
  have : Real.log M = ∑ q ∈ Q, Real.log q :=
    log_prod_cast _ (fun p hp => prime_ne_zero_of_mem hp)
  linarith

/-- `8 K k ≤ J` with `K = 20`, from `k log m ≤ m / 5000` and `J ≥ m / (16 log m)`. -/
theorem small_real {L m k J : ℝ} (hL : 0 < L) (hm : 0 ≤ m) (hk : k * L ≤ m / 5000)
    (hJ : m / (16 * L) ≤ J) : 8 * 20 * k ≤ J := by
  refine le_trans ?_ hJ
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The bounds on `s` used in the proof. -/
theorem s_real {L LL m s : ℝ} (hL : 3 ≤ L) (hLLL : LL ≤ L)
    (hcube : L ^ 3 ≤ 1 / 1000 * m) (hs : s ≤ 1 + 9 * L * LL) :
    4 * s ≤ m ∧ 2 * s ≤ m / (4 * L) := by
  have hL2 : 1 + 9 * L * LL ≤ 10 * L ^ 2 := by nlinarith
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The final count. -/
theorem count_real {L LL s z n : ℝ} (hL : 3 ≤ L) (hLL : 1 ≤ LL) (hs : s ≤ 1 + 9 * L * LL)
    (hz : z ≤ 2 * s) (hn : n ≤ 8 * L) : z + (n + 1) ≤ 29 * L * LL := by
  nlinarith

/-- The reduction modulo `M = ∏ Q`, for `Q` as in `exists_Q`. -/
theorem reduce_Q {m y : ℕ} (hm : 160 ≤ m) (hcube : Real.log m ^ 3 ≤ 1 / 1000 * m)
    (hJ : (m : ℝ) / (16 * Real.log m) ≤ (auxPrimes m).card)
    (hP₂ : (m : ℝ) / (4 * Real.log m) ≤ (primesIoc m (2 * m)).card)
    (hm4h : m ^ 4 ≤ primorial (m / 2))
    {Q : Finset ℕ} (hQne : Q.Nonempty) (hQmem : ∀ q ∈ Q, q.Prime ∧ m < 2 * q ∧ q ≤ m)
    (hQsub : Q ⊆ primesIoc (m / 2) (2 * m)) (hPm : m ^ 3 * ∏ q ∈ Q, q ≤ y)
    (hyM : y < m ^ 4 * ∏ q ∈ Q, q) (hQcard : (Q.card : ℝ) * Real.log m ≤ m / 5000) :
    ∃ n : ℕ, (n : ℝ) ≤ 29 * Real.log m * Real.log (Real.log m) ∧
      SumDiv (primorial (2 * m)) y n := by
  have hmr : (160 : ℝ) ≤ m := by exact_mod_cast hm
  have hL3 := three_le_log hm
  have hLL1 := one_le_log_log hm
  set L := Real.log m with hLdef
  set LL := Real.log L with hLLdef
  have hL0 : 0 < L := by linarith
  have hLLL : LL ≤ L := by
    have := Real.log_le_sub_one_of_pos hL0
    linarith
  set h := m / 2 with hh
  set M := ∏ q ∈ Q, q with hM
  have hM0 : 0 < M := Finset.prod_pos fun q hq => (hQmem q hq).1.pos
  -- the moduli `q j`
  set q : Fin Q.card → ℕ := fun j => Q.orderEmbOfFin rfl j with hqdef
  have hqQ : ∀ j, q j ∈ Q := fun j => Q.orderEmbOfFin_mem rfl j
  have hprod : ∏ j, q j = M := by
    rw [hM]
    conv_rhs => rw [← Q.image_orderEmbOfFin_univ rfl]
    rw [prod_image (fun a _ b _ h => (Q.orderEmbOfFin rfl).injective h)]
  have hsmall : 8 * 20 * Q.card ≤ (auxPrimes m).card := by
    exact_mod_cast small_real hL0 (by positivity) hQcard hJ
  have hJm : (auxPrimes m).card ≤ m := by
    calc (auxPrimes m).card ≤ (Finset.Ioc (m / 4) (m / 2)).card := Finset.card_filter_le _ _
      _ ≤ m := by rw [Nat.card_Ioc]; omega
  have hq : CoverHyp m m 20 q (multSet m) :=
    { prime := fun j => (hQmem _ (hqQ j)).1
      lower := fun j => (hQmem _ (hqQ j)).2.1
      upper := fun j => (hQmem _ (hqQ j)).2.2
      inj := (Q.orderEmbOfFin rfl).injective
      small := hsmall
      large := hm
      le_n := le_rfl
      one_le_K := by norm_num
      C_nonempty := ⟨1, by simp [multSet]; omega⟩
      C_mem := fun c hc => by
        have h1 := mem_multSet hc
        exact ⟨h1.1, h1.2.2, by omega, fun p hp =>
          (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans h1.2.1⟩
      C_cap := fun j v => cap_multSet hm (by have := (hQmem _ (hqQ j)).2.1; omega)
        (hQmem _ (hqQ j)).2.2 v }
  have hk1 : 1 ≤ Q.card := Finset.card_pos.mpr hQne
  obtain ⟨s, hs, hfam⟩ := exists_family_full hq hk1 (by norm_num)
  have hsL : (s : ℝ) ≤ 1 + 9 * L * LL := by
    have := log_ratio_le hsmall (by norm_num) hk1 (Real.log_le_log (y := m)
      (by exact_mod_cast (show 0 < (auxPrimes m).card by omega)) (by exact_mod_cast hJm))
    have h9 : 0 ≤ 9 * L := by positivity
    have h1 := mul_le_mul_of_nonneg_left this h9
    linarith
  obtain ⟨h4s, h2s⟩ := s_real hL3 hLLL hcube hsL
  -- the primes `t ∈ (m, 2m]`
  have h2s' : 2 * s ≤ (primesIoc m (2 * m)).card := by
    have : ((2 * s : ℕ) : ℝ) ≤ (primesIoc m (2 * m)).card := by
      push_cast; exact h2s.trans hP₂
    exact_mod_cast this
  have h4s' : 4 * s ≤ m := by
    have : ((4 * s : ℕ) : ℝ) ≤ m := by push_cast; exact h4s
    exact_mod_cast this
  have hP₂T : ∀ t ∈ primesIoc m (2 * m), DistPrime m q t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := mem_primesIoc.mp ht
    exact ⟨h3, by omega, h2, fun j hj => by have := (hQmem _ (hqQ j)).2.2; omega⟩
  obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq h2s'
  obtain ⟨T₁, hT₁sub, hT₁card⟩ := Finset.exists_subset_card_eq (show s ≤ T₀.card by omega)
  have hT₂card : (T₀ \ T₁).card = s := by
    have := Finset.card_sdiff_add_card_eq_card hT₁sub
    omega
  have hT₁ : ∀ t ∈ T₁, DistPrime m q t := fun t ht => hP₂T t (hT₀sub (hT₁sub ht))
  have hT₂ : ∀ t ∈ T₀ \ T₁, DistPrime m q t := fun t ht =>
    hP₂T t (hT₀sub (Finset.mem_sdiff.mp ht).1)
  obtain ⟨Sig₁, hSig₁, hc₁⟩ := hfam T₁ hT₁ hT₁card.ge
  obtain ⟨Sig₂, hSig₂, hc₂⟩ := hfam (T₀ \ T₁) hT₂ hT₂card.ge
  obtain ⟨Z, hZcard, hZprop, hZmod, hZle⟩ := exists_sum_modEq (Finset.prod_pos fun j _ =>
    (hq.prime j).pos) Finset.disjoint_sdiff hT₂ hSig₁ hSig₂ hc₁ hc₂ y
  rw [hprod] at hZprop hZmod hZle
  -- the reduction
  have hh2m : h ≤ 2 * m := by omega
  have hfac : primorial (2 * m) = primorial h * (∏ p ∈ primesIoc h (2 * m) \ Q, p) * M := by
    rw [primorial_eq_mul_prod_primesIoc hh2m, ← Finset.prod_sdiff hQsub, mul_assoc]
  have hMdvd : M ∣ primorial (2 * m) := ⟨primorial h * (∏ p ∈ primesIoc h (2 * m) \ Q, p),
    by rw [hfac]; ring⟩
  have hdivM : primorial (2 * m) / M = primorial h * (∏ p ∈ primesIoc h (2 * m) \ Q, p) := by
    rw [hfac]; exact Nat.mul_div_cancel _ hM0
  have key : ∀ T ⊆ primesIoc m (2 * m), ∀ z, TermOK m q T z → z ∣ primorial (2 * m) := by
    intro T hT z hz
    refine dvd_primorial_of_squarefree hz.1 fun p hp => ?_
    rcases hz.2.2 p hp with h1 | h1 | ⟨j, rfl⟩
    · omega
    · exact (mem_primesIoc.mp (hT h1)).2.1
    · have := (hQmem _ (hqQ j)).2.2; omega
  have hZdiv : ∀ z ∈ Z, z ∣ primorial (2 * m) ∧ ¬ M ∣ z := by
    intro z hz
    refine ⟨?_, (hZprop z hz).2.2⟩
    rcases (hZprop z hz).1 with h1 | h1
    · exact key T₁ (hT₁sub.trans hT₀sub) z h1
    · exact key _ ((Finset.sdiff_subset).trans hT₀sub) z h1
  have hZy : ∑ z ∈ Z, z ≤ y := by
    calc ∑ z ∈ Z, z ≤ 2 * s * (2 * m * m * M) := hZle
      _ = (4 * s) * (m * m * M) := by ring
      _ ≤ m * (m * m * M) := Nat.mul_le_mul_right _ h4s'
      _ = m ^ 3 * M := by ring
      _ ≤ y := hPm
  have hu4 : (y - ∑ z ∈ Z, z) / M < m ^ 4 := by
    rw [Nat.div_lt_iff_lt_mul hM0]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hyM
  have hrest : SumDiv (primorial (2 * m) / M) ((y - ∑ z ∈ Z, z) / M)
      (Nat.log 2 ((y - ∑ z ∈ Z, z) / M) + 1) := by
    rw [hdivM]
    exact (sumDiv_greedy (hu4.le.trans hm4h)).of_dvd (dvd_mul_right _ _)
      (mul_ne_zero (primorial_pos h).ne'
        (Finset.prod_pos fun t ht => (mem_primesIoc.mp (Finset.mem_sdiff.mp ht).1).2.2.pos).ne')
  refine ⟨_, ?_, SumDiv.reduce (primorial_pos _).ne' hMdvd Z hZdiv hZmod hZy hrest⟩
  have hlog := natLog_two_le (by omega : 1 ≤ m)
    (hu4.le.trans (Nat.pow_le_pow_right (by omega) (by omega)) : _ ≤ m ^ 5)
  have hZc : (Z.card : ℝ) ≤ 2 * s := by exact_mod_cast hZcard
  push_cast
  exact count_real hL3 hLL1 hsL hZc hlog

end ShortSums.LocalAux

namespace ShortSums

open LocalAux in
/-- **Proposition 2, first assertion**, with `a = 10⁻⁴`. For large `m`, every
`0 ≤ y ≤ e^{m/10⁴}` is a sum of at most `C log m log log m` distinct divisors of `(2m)#`. -/
theorem local_sumDiv : ∃ C : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ y : ℕ,
    (y : ℝ) ≤ Real.exp (m / 10000) →
      SumDiv (primorial (2 * m)) y ⌊C * Real.log m * Real.log (Real.log m)⌋₊ := by
  obtain ⟨X₁, hX₁⟩ := eventually_sum_log_primesIoc 0 (1 / 2) le_rfl (by norm_num)
  obtain ⟨X₂, hX₂⟩ := eventually_sum_log_primesIoc (1 / 2) 1 (by norm_num) (by norm_num)
  obtain ⟨X₃, hX₃⟩ := eventually_card_primesIoc_ge (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨X₄, hX₄⟩ := eventually_card_primesIoc_ge 1 2 (by norm_num) (by norm_num)
  obtain ⟨X₅, hX₅⟩ := eventually_log_cube (c := 1 / 1000) (by norm_num)
  refine ⟨29, max (max (max X₁ X₂) (max X₃ X₄)) (max X₅ 160), fun m hm y hy => ?_⟩
  have hm1 : X₁ ≤ m := le_trans (by simp) hm
  have hm2 : X₂ ≤ m := le_trans (by simp) hm
  have hm3 : X₃ ≤ m := le_trans (by simp) hm
  have hm4 : X₄ ≤ m := le_trans (by simp) hm
  have hm5 : X₅ ≤ m := le_trans (by simp) hm
  have hm160 : 160 ≤ m := le_trans (by simp) hm
  have hmr : (160 : ℝ) ≤ m := by exact_mod_cast hm160
  have hL3 := three_le_log hm160
  have hLL1 := one_le_log_log hm160
  have hcount : ∀ n : ℕ, (n : ℝ) ≤ 29 * Real.log m * Real.log (Real.log m) →
      n ≤ ⌊(29 : ℝ) * Real.log m * Real.log (Real.log m)⌋₊ := fun n hn => Nat.le_floor hn
  -- `m⁴ ≤ (m/2)#`
  have hP1 : (m : ℝ) / 4 ≤ Real.log (primorial (m / 2)) := by
    have := (hX₁ m hm1).1
    rw [floor_half, zero_mul, Nat.floor_zero] at this
    rw [primorial_eq_mul_prod_primesIoc (Nat.zero_le _), primorial_zero, one_mul,
      log_prod_cast _ (fun p hp => prime_ne_zero_of_mem hp)]
    linarith
  have hm4h : m ^ 4 ≤ primorial (m / 2) := by
    have hcube : Real.log m ^ 3 ≤ 1 / 1000 * m := hX₅ m hm5
    have hL2 : Real.log m ≤ Real.log m ^ 2 := by nlinarith
    have hL3' : Real.log m ^ 2 ≤ Real.log m ^ 3 := by nlinarith
    have h1 : Real.log ((m ^ 4 : ℕ) : ℝ) ≤ Real.log (primorial (m / 2)) := by
      push_cast
      rw [Real.log_pow]
      push_cast
      nlinarith
    exact_mod_cast (Real.log_le_log_iff (by positivity)
      (by exact_mod_cast primorial_pos _)).mp h1
  by_cases hy4 : y < m ^ 4
  · -- small `y`: greedy
    refine ((sumDiv_greedy (hy4.le.trans hm4h)).of_dvd
      ⟨_, primorial_eq_mul_prod_primesIoc (by omega : m / 2 ≤ 2 * m)⟩
      (primorial_pos _).ne').mono (hcount _ ?_)
    have := natLog_two_le (by omega : 1 ≤ m)
      (hy4.le.trans (Nat.pow_le_pow_right (by omega) (by omega)) : y ≤ m ^ 5)
    push_cast
    nlinarith
  push Not at hy4
  have hS1 : (m : ℝ) / 4 ≤ ∑ p ∈ primesIoc (m / 2) m, Real.log p := by
    have := (hX₂ m hm2).1
    rw [floor_half, floor_one_mul] at this
    linarith
  have hJ : (m : ℝ) / (16 * Real.log m) ≤ (auxPrimes m).card := by
    have := hX₃ m hm3
    rw [floor_quarter, floor_half] at this
    rw [auxPrimes]
    have e : (1 / 2 - 1 / 4 : ℝ) * m / (4 * Real.log m) = (m : ℝ) / (16 * Real.log m) := by
      ring
    linarith
  have hP₂ : (m : ℝ) / (4 * Real.log m) ≤ (primesIoc m (2 * m)).card := by
    have := hX₄ m hm4
    rw [floor_one_mul, floor_two_mul] at this
    have e : (2 - 1 : ℝ) * m / (4 * Real.log m) = (m : ℝ) / (4 * Real.log m) := by ring
    linarith
  obtain ⟨Q, hQne, hQmem, hQsub, hPm, hyM, hQcard⟩ := exists_Q hm160 hS1 hy hy4
  obtain ⟨n, hn, hS⟩ :=
    reduce_Q hm160 (hX₅ m hm5) hJ hP₂ hm4h hQne hQmem hQsub hPm hyM hQcard
  exact hS.mono (hcount n hn)

end ShortSums
