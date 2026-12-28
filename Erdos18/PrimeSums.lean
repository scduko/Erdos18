/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.PrimeEstimates

/-!
# Further prime sums

* `∑_{p ≤ u} log p / (p - 1) ≪ log u` (dyadic blocks and `θ(y) ≤ y log 4`).
* Many squarefree integers up to `n` have all prime factors at most `n^{2/5}`: the products
  `p₁ p₂ d` with `n^{1/3} < p₁ < p₂ ≤ n^{2/5}` prime and `d ≤ n/(p₁p₂)` squarefree are distinct, and
  `∑_{n^{1/3} < p ≤ n^{2/5}} 1/p ≫ 1` (dyadic blocks and the prime number theorem).
-/

@[expose] public section

open Finset Real

namespace ShortSums

namespace PrimeSumsAux

theorem log_div_pred_block (u i : ℕ) :
    ∑ p ∈ ((Finset.Icc 1 u).filter Nat.Prime).filter (fun p => Nat.log 2 p = i),
      Real.log p / ((p : ℝ) - 1) ≤ 8 * Real.log 2 := by
  set F := ((Finset.Icc 1 u).filter Nat.Prime).filter (fun p => Nat.log 2 p = i) with hF
  have h2i : (0 : ℝ) < 2 ^ i := by positivity
  have hterm : ∀ p ∈ F, Real.log p / ((p : ℝ) - 1) ≤ (2 / 2 ^ i) * Real.log p := by
    intro p hp
    simp only [F, mem_filter, mem_Icc] at hp
    obtain ⟨⟨⟨_, _⟩, hpr⟩, hlog⟩ := hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hpi : (2 : ℝ) ^ i ≤ p := by
      have := Nat.pow_log_le_self 2 hpr.ne_zero
      rw [hlog] at this
      exact_mod_cast this
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    rw [div_le_iff₀ (by linarith)]
    calc Real.log p = (2 / 2 ^ i) * Real.log p * (2 ^ i / 2) := by field_simp
      _ ≤ (2 / 2 ^ i) * Real.log p * ((p : ℝ) - 1) := by gcongr; linarith
  have hsub : F ⊆ (Finset.Ioc 0 (2 ^ (i + 1))).filter Nat.Prime := by
    intro p hp
    simp only [F, mem_filter, mem_Icc, mem_Ioc] at hp ⊢
    obtain ⟨⟨⟨_, _⟩, hpr⟩, hlog⟩ := hp
    refine ⟨⟨hpr.pos, ?_⟩, hpr⟩
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p
    rw [hlog] at this
    exact this.le
  have htheta : ∑ p ∈ F, Real.log p ≤ Real.log 4 * 2 ^ (i + 1) := by
    calc ∑ p ∈ F, Real.log p
        ≤ ∑ p ∈ (Finset.Ioc 0 (2 ^ (i + 1))).filter Nat.Prime, Real.log p :=
          sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
      _ = Chebyshev.theta ((2 ^ (i + 1) : ℕ) : ℝ) := by
          rw [Chebyshev.theta, Nat.floor_natCast]
      _ ≤ Real.log 4 * ((2 ^ (i + 1) : ℕ) : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = Real.log 4 * 2 ^ (i + 1) := by push_cast; ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  calc ∑ p ∈ F, Real.log p / ((p : ℝ) - 1)
      ≤ ∑ p ∈ F, (2 / 2 ^ i) * Real.log p := sum_le_sum hterm
    _ = (2 / 2 ^ i) * ∑ p ∈ F, Real.log p := by rw [mul_sum]
    _ ≤ (2 / 2 ^ i) * (Real.log 4 * 2 ^ (i + 1)) := by gcongr
    _ = 8 * Real.log 2 := by rw [hlog4, pow_succ]; field_simp; ring

end PrimeSumsAux

open PrimeSumsAux in
/-- `∑_{p ≤ u} log p / (p - 1) ≤ C log u` for `u ≥ 2`. -/
theorem sum_log_div_pred_le : ∃ C : ℝ, ∀ u : ℕ, 2 ≤ u →
    ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) ≤ C * Real.log u := by
  refine ⟨16, fun u hu => ?_⟩
  have hmaps : ∀ p ∈ (Finset.Icc 1 u).filter Nat.Prime,
      Nat.log 2 p ∈ Finset.range (Nat.log 2 u + 1) := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hp.1.2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hL : (Nat.log 2 u : ℝ) * Real.log 2 ≤ Real.log u := by
    have h := Nat.pow_log_le_self 2 (by omega : u ≠ 0)
    have h' : (2 : ℝ) ^ (Nat.log 2 u) ≤ u := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rwa [Real.log_pow] at this
  have hu2 : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) (by exact_mod_cast hu)
  calc ∑ i ∈ range (Nat.log 2 u + 1), ∑ p ∈ ((Finset.Icc 1 u).filter Nat.Prime).filter
        (fun p => Nat.log 2 p = i), Real.log p / ((p : ℝ) - 1)
      ≤ ∑ i ∈ range (Nat.log 2 u + 1), 8 * Real.log 2 :=
        sum_le_sum fun i _ => log_div_pred_block u i
    _ = (Nat.log 2 u + 1) * (8 * Real.log 2) := by simp
    _ ≤ 16 * Real.log u := by nlinarith

/-- Squarefree integers up to `n` with all prime factors at most `n^{2/5}`. -/
noncomputable def smoothSqfree (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter
    (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, (p : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ))

namespace PrimeSumsAux

/-- Dyadic block: `∑_{2^k < p ≤ 2^{k+1}} 1/p ≥ 1/(4(k+1))` for large `k`. -/
theorem inv_primes_block : ∃ k₀ : ℕ, ∀ k ≥ k₀,
    1 / (4 * ((k : ℝ) + 1)) ≤ ∑ p ∈ primesIoc (2 ^ k) (2 ^ (k + 1)), 1 / (p : ℝ) := by
  obtain ⟨X, hX⟩ := eventually_sum_log_primesIoc 1 2 (by norm_num) (by norm_num)
  refine ⟨X, fun k hk => ?_⟩
  have hkX : X ≤ 2 ^ k := le_trans hk (Nat.lt_two_pow_self).le
  have h := (hX (2 ^ k) hkX).1
  have e1 : ⌊(1 : ℝ) * ((2 ^ k : ℕ) : ℝ)⌋₊ = 2 ^ k := by rw [one_mul, Nat.floor_natCast]
  have e2 : ⌊(2 : ℝ) * ((2 ^ k : ℕ) : ℝ)⌋₊ = 2 ^ (k + 1) := by
    rw [show (2 : ℝ) * ((2 ^ k : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_natCast]
  rw [e1, e2] at h
  set P := primesIoc (2 ^ k) (2 ^ (k + 1)) with hP
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set M : ℝ := 2 ^ (k + 1) with hM_def
  have hM : 0 < M := by positivity
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hterm : ∀ p ∈ P, Real.log p / (M * ((k : ℝ) + 1)) ≤ 1 / (p : ℝ) := by
    intro p hp
    obtain ⟨-, hp2, hpr⟩ := mem_primesIoc.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hpM : (p : ℝ) ≤ M := by rw [hM_def]; exact_mod_cast hp2
    have hlogp : Real.log p ≤ (k + 1 : ℝ) := by
      calc Real.log p ≤ Real.log M := Real.log_le_log hp0 hpM
        _ = (k + 1 : ℝ) * Real.log 2 := by rw [hM_def, Real.log_pow]; push_cast; ring
        _ ≤ (k + 1 : ℝ) * 1 := by gcongr
        _ = k + 1 := mul_one _
    rw [div_le_div_iff₀ (by positivity) hp0]
    calc Real.log p * p ≤ (k + 1) * M := mul_le_mul hlogp hpM hp0.le hk1.le
      _ = 1 * (M * (k + 1)) := by ring
  calc 1 / (4 * ((k : ℝ) + 1))
      = ((2 - 1) / 2 * ((2 ^ k : ℕ) : ℝ)) / (M * ((k : ℝ) + 1)) := by
        rw [hM_def]; push_cast; field_simp; ring
    _ ≤ (∑ p ∈ P, Real.log p) / (M * ((k : ℝ) + 1)) := by gcongr
    _ = ∑ p ∈ P, Real.log p / (M * ((k : ℝ) + 1)) := by rw [sum_div]
    _ ≤ ∑ p ∈ P, 1 / (p : ℝ) := sum_le_sum hterm

theorem sum_primesIoc_split (f : ℕ → ℝ) {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    ∑ p ∈ primesIoc x z, f p = ∑ p ∈ primesIoc x y, f p + ∑ p ∈ primesIoc y z, f p := by
  simp only [primesIoc, sum_filter]
  rw [sum_Ioc_consecutive _ hxy hyz]

/-- `∑_{2^a < p ≤ 2^b} 1/p ≥ (b - a)/(4 b)` for `k₀ ≤ a ≤ b`. -/
theorem inv_primes_range : ∃ k₀ : ℕ, ∀ a b : ℕ, k₀ ≤ a → a ≤ b →
    ((b : ℝ) - a) / (4 * b) ≤ ∑ p ∈ primesIoc (2 ^ a) (2 ^ b), 1 / (p : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := inv_primes_block
  refine ⟨max k₀ 1, fun a b ha hab => ?_⟩
  induction b, hab using Nat.le_induction with
  | base => simp [primesIoc]
  | succ b hab ih =>
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (le_trans (le_max_right _ _) ha).trans hab
    rw [sum_primesIoc_split _ (Nat.pow_le_pow_right (by norm_num) hab)
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ b))]
    have hblock := hk₀ b (le_trans (le_max_left _ _) (ha.trans hab))
    have hba : (a : ℝ) ≤ b := by exact_mod_cast hab
    have step : (((b + 1 : ℕ) : ℝ) - a) / (4 * ((b + 1 : ℕ) : ℝ)) ≤
        ((b : ℝ) - a) / (4 * b) + 1 / (4 * ((b : ℝ) + 1)) := by
      push_cast
      have : ((b : ℝ) - a) / (4 * ((b : ℝ) + 1)) ≤ ((b : ℝ) - a) / (4 * b) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
      calc ((b : ℝ) + 1 - a) / (4 * ((b : ℝ) + 1))
          = ((b : ℝ) - a) / (4 * ((b : ℝ) + 1)) + 1 / (4 * ((b : ℝ) + 1)) := by ring
        _ ≤ _ := by linarith
    linarith

theorem natCast_div_sub_one_le (n m : ℕ) : (n : ℝ) / m - 1 ≤ ((n / m : ℕ) : ℝ) := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  linarith [Nat.lt_floor_add_one ((n : ℝ) / m)]

theorem sum_card_sqfree_ge (n : ℕ) (A B : Finset ℕ) :
    (n : ℝ) / 4 * ((∑ p ∈ A, 1 / (p : ℝ)) * ∑ q ∈ B, 1 / (q : ℝ)) -
        ((A.card : ℝ) * B.card) / 4 ≤
      ∑ x ∈ A ×ˢ B, (((Icc 1 (n / (x.1 * x.2))).filter Squarefree).card : ℝ) := by
  calc (n : ℝ) / 4 * ((∑ p ∈ A, 1 / (p : ℝ)) * ∑ q ∈ B, 1 / (q : ℝ)) -
        ((A.card : ℝ) * B.card) / 4
      = ∑ x ∈ A ×ˢ B, ((n : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) - 1) / 4 := by
        have e : ∀ x ∈ A ×ˢ B, ((n : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) - 1) / 4 =
            (n : ℝ) / 4 * (1 / (x.1 : ℝ) * (1 / (x.2 : ℝ))) - 1 / 4 := by
          intro x _; push_cast; ring
        rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_const, card_product, sum_product,
          sum_mul_sum, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ∑ x ∈ A ×ˢ B, (((n / (x.1 * x.2) : ℕ) : ℝ)) / 4 := by
        gcongr with x hx; exact natCast_div_sub_one_le _ _
    _ ≤ _ := by gcongr with x hx; exact card_squarefree_ge _

theorem sigma_facts {n a b c : ℕ} (hn : n < 2 ^ (2 * a + b))
    {p₁ p₂ d : ℕ} (h1 : p₁ ∈ primesIoc (2 ^ a) (2 ^ b)) (h2 : p₂ ∈ primesIoc (2 ^ b) (2 ^ c))
    (hd : d ∈ (Icc 1 (n / (p₁ * p₂))).filter Squarefree) :
    p₁.Prime ∧ 2 ^ a < p₁ ∧ p₁ ≤ 2 ^ b ∧ p₂.Prime ∧ 2 ^ b < p₂ ∧ p₂ ≤ 2 ^ c ∧
      1 ≤ d ∧ d < 2 ^ a ∧ p₁ * p₂ * d ≤ n ∧ Squarefree d := by
  obtain ⟨h1a, h1b, hp1⟩ := mem_primesIoc.mp h1
  obtain ⟨h2a, h2b, hp2⟩ := mem_primesIoc.mp h2
  simp only [mem_filter, mem_Icc] at hd
  obtain ⟨⟨hd1, hdn⟩, hsq⟩ := hd
  have hpos : 0 < p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
  have hdn' : d * (p₁ * p₂) ≤ n := (Nat.le_div_iff_mul_le hpos).mp hdn
  have hab : 2 ^ a * 2 ^ b ≤ p₁ * p₂ := Nat.mul_le_mul h1a.le h2a.le
  have hd2 : d < 2 ^ a := by
    have : d * (p₁ * p₂) < 2 ^ a * (p₁ * p₂) := by
      calc d * (p₁ * p₂) ≤ n := hdn'
        _ < 2 ^ (2 * a + b) := hn
        _ = 2 ^ a * (2 ^ a * 2 ^ b) := by ring
        _ ≤ 2 ^ a * (p₁ * p₂) := Nat.mul_le_mul_left _ hab
    exact Nat.lt_of_mul_lt_mul_right this
  exact ⟨hp1, h1a, h1b, hp2, h2a, h2b, hd1, hd2, by rw [mul_comm]; exact hdn', hsq⟩

theorem sum_card_le_smoothSqfree (n a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : n < 2 ^ (2 * a + b)) (hc : ((2 ^ c : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ)) :
    ∑ x ∈ primesIoc (2 ^ a) (2 ^ b) ×ˢ primesIoc (2 ^ b) (2 ^ c),
      ((Icc 1 (n / (x.1 * x.2))).filter Squarefree).card ≤ (smoothSqfree n).card := by
  have hpab : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have hpbc : 2 ^ b ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hbc
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun x => x.1.1 * x.1.2 * x.2) ?_ ?_
  · rintro ⟨⟨p₁, p₂⟩, d⟩ hx
    rw [mem_coe, mem_sigma, mem_product] at hx
    dsimp only at hx ⊢
    obtain ⟨hp1, h1a, h1b, hp2, h2a, h2b, hd1, hd2, hdn, hsq⟩ := sigma_facts hn hx.1.1 hx.1.2 hx.2
    rw [mem_coe, smoothSqfree, mem_filter, mem_Icc]
    have hcop1 : Nat.Coprime p₁ d :=
      (Nat.Prime.coprime_iff_not_dvd hp1).mpr (Nat.not_dvd_of_pos_of_lt hd1 (by omega))
    have hcop2 : Nat.Coprime p₂ d :=
      (Nat.Prime.coprime_iff_not_dvd hp2).mpr (Nat.not_dvd_of_pos_of_lt hd1 (by omega))
    have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp1 hp2).mpr (by omega)
    refine ⟨⟨Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hd1, hdn⟩, ?_, ?_⟩
    · exact Nat.squarefree_mul_iff.mpr ⟨Nat.Coprime.mul_left hcop1 hcop2,
        Nat.squarefree_mul_iff.mpr ⟨hcop12, hp1.prime.squarefree, hp2.prime.squarefree⟩, hsq⟩
    · intro q hq
      rw [Nat.mem_primeFactors] at hq
      obtain ⟨hqp, hqd, -⟩ := hq
      have hqc : q ≤ 2 ^ c := by
        rcases (Nat.Prime.dvd_mul hqp).mp hqd with h | h
        · rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
          · have := Nat.le_of_dvd hp1.pos h; omega
          · have := Nat.le_of_dvd hp2.pos h; omega
        · have := Nat.le_of_dvd hd1 h; omega
      exact le_trans (by exact_mod_cast hqc) hc
  · rintro ⟨⟨p₁, p₂⟩, d⟩ hx ⟨⟨q₁, q₂⟩, e⟩ hy heq
    rw [mem_coe, mem_sigma, mem_product] at hx hy
    dsimp only at hx hy heq
    obtain ⟨hp1, h1a, h1b, hp2, h2a, h2b, hd1, hd2, -, -⟩ := sigma_facts hn hx.1.1 hx.1.2 hx.2
    obtain ⟨hq1, k1a, k1b, hq2, k2a, k2b, he1, he2, -, -⟩ := sigma_facts hn hy.1.1 hy.1.2 hy.2
    obtain rfl : p₂ = q₂ := by
      have hdvd : p₂ ∣ q₁ * q₂ * e := heq ▸ dvd_mul_of_dvd_left (dvd_mul_left p₂ p₁) d
      rcases (Nat.Prime.dvd_mul hp2).mp hdvd with h | h
      · rcases (Nat.Prime.dvd_mul hp2).mp h with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hp2 hq1).mp h; omega
        · exact (Nat.prime_dvd_prime_iff_eq hp2 hq2).mp h
      · have := Nat.le_of_dvd he1 h; omega
    have heq' : p₁ * d = q₁ * e := by
      apply Nat.eq_of_mul_eq_mul_right hp2.pos
      calc p₁ * d * p₂ = p₁ * p₂ * d := by ring
        _ = q₁ * p₂ * e := heq
        _ = q₁ * e * p₂ := by ring
    obtain rfl : p₁ = q₁ := by
      have hdvd : p₁ ∣ q₁ * e := heq' ▸ dvd_mul_right p₁ d
      rcases (Nat.Prime.dvd_mul hp1).mp hdvd with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hp1 hq1).mp h
      · have := Nat.le_of_dvd he1 h; omega
    obtain rfl : d = e := Nat.eq_of_mul_eq_mul_left hp1.pos heq'
    rfl

end PrimeSumsAux

open PrimeSumsAux in
/-- There is `K ≥ 16` such that for all large `n`, at least `2n/K` squarefree integers up to `n`
have all prime factors at most `n^{2/5}` (`smoothSqfree n`). -/
theorem card_smoothSqfree_ge : ∃ K : ℕ, 16 ≤ K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    2 * n ≤ K * (smoothSqfree n).card := by
  obtain ⟨k₀, hk₀⟩ := inv_primes_range
  refine ⟨100000, by norm_num, (2 ^ 30) ^ (max 20 k₀), fun n hn => ?_⟩
  obtain ⟨t, ht_def⟩ : ∃ t, t = Nat.log (2 ^ 30) n := ⟨_, rfl⟩
  have ht : max 20 k₀ ≤ t := ht_def ▸ Nat.le_log_of_pow_le (by norm_num) hn
  have ht20 : 20 ≤ t := le_trans (le_max_left _ _) ht
  have htk : k₀ ≤ t := le_trans (le_max_right _ _) ht
  have hn0 : n ≠ 0 := by
    have : 0 < (2 ^ 30) ^ (max 20 k₀) := by positivity
    omega
  have h1 : 2 ^ (30 * t) ≤ n := by rw [pow_mul, ht_def]; exact Nat.pow_log_le_self _ hn0
  have h2 : n < 2 ^ (2 * (10 * t + 10) + (11 * t + 10)) := by
    have := Nat.lt_pow_succ_log_self (b := 2 ^ 30) (by norm_num) n
    rw [← ht_def, ← pow_mul] at this
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hc : ((2 ^ (12 * t) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
    have hnr : ((2 : ℝ) ^ (30 * t)) ≤ n := by exact_mod_cast h1
    have e : ((2 ^ (12 * t) : ℕ) : ℝ) = ((2 : ℝ) ^ (30 * t)) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) (30 * t), ← Real.rpow_mul (by norm_num),
        show ((30 * t : ℕ) : ℝ) * (2 / 5) = ((12 * t : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      push_cast; rfl
    rw [e]
    exact Real.rpow_le_rpow (by positivity) hnr (by norm_num)
  set A := primesIoc (2 ^ (10 * t + 10)) (2 ^ (11 * t + 10)) with hA_def
  set B := primesIoc (2 ^ (11 * t + 10)) (2 ^ (12 * t)) with hB_def
  have hcount := sum_card_le_smoothSqfree n (10 * t + 10) (11 * t + 10) (12 * t)
    (by omega) (by omega) h2 hc
  have hlow := sum_card_sqfree_ge n A B
  have hSA := hk₀ (10 * t + 10) (11 * t + 10) (by omega) (by omega)
  have hSB := hk₀ (11 * t + 10) (12 * t) (by omega) (by omega)
  rw [← hA_def] at hSA hcount
  rw [← hB_def] at hSB hcount
  set SA := ∑ p ∈ A, 1 / (p : ℝ)
  set SB := ∑ p ∈ B, 1 / (p : ℝ)
  have ht' : (20 : ℝ) ≤ t := by exact_mod_cast ht20
  have hSA' : 1 / 48 ≤ SA := by
    refine le_trans ?_ hSA
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hSB' : 1 / 96 ≤ SB := by
    refine le_trans ?_ hSB
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hprod : 1 / 4608 ≤ SA * SB := by
    calc (1 : ℝ) / 4608 = (1 / 48) * (1 / 96) := by norm_num
      _ ≤ SA * SB := mul_le_mul hSA' hSB' (by norm_num) (by linarith)
  have hcardA : (A.card : ℝ) ≤ 2 ^ (11 * t + 10) := by
    have : A.card ≤ 2 ^ (11 * t + 10) := by
      calc A.card ≤ (Ioc (2 ^ (10 * t + 10)) (2 ^ (11 * t + 10))).card := card_filter_le _ _
        _ ≤ 2 ^ (11 * t + 10) := by rw [Nat.card_Ioc]; exact Nat.sub_le _ _
    exact_mod_cast this
  have hcardB : (B.card : ℝ) ≤ 2 ^ (12 * t) := by
    have : B.card ≤ 2 ^ (12 * t) := by
      calc B.card ≤ (Ioc (2 ^ (11 * t + 10)) (2 ^ (12 * t))).card := card_filter_le _ _
        _ ≤ 2 ^ (12 * t) := by rw [Nat.card_Ioc]; exact Nat.sub_le _ _
    exact_mod_cast this
  have hAB : (A.card : ℝ) * B.card ≤ 2 ^ (23 * t + 10) := by
    calc (A.card : ℝ) * B.card ≤ 2 ^ (11 * t + 10) * 2 ^ (12 * t) :=
          mul_le_mul hcardA hcardB (by positivity) (by positivity)
      _ = 2 ^ (23 * t + 10) := by rw [← pow_add]; ring_nf
  have hsmall : (2 : ℝ) ^ (23 * t + 10) * 2 ^ 15 ≤ n := by
    have : 2 ^ (23 * t + 10) * 2 ^ 15 ≤ n := by
      calc 2 ^ (23 * t + 10) * 2 ^ 15 = 2 ^ (23 * t + 25) := by rw [← pow_add]
        _ ≤ 2 ^ (30 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := h1
    exact_mod_cast this
  have hS : ∑ x ∈ A ×ˢ B, (((Icc 1 (n / (x.1 * x.2))).filter Squarefree).card : ℝ) ≤
      (smoothSqfree n).card := by exact_mod_cast hcount
  have hn4 : (n : ℝ) / 4 * (1 / 4608) ≤ (n : ℝ) / 4 * (SA * SB) :=
    mul_le_mul_of_nonneg_left hprod (by positivity)
  have hfinal : ((2 * n : ℕ) : ℝ) ≤ ((100000 * (smoothSqfree n).card : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hfinal

end ShortSums
