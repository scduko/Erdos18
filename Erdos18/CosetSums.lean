/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Many
public import Erdos18.Trim
public import Erdos18.Atom

/-!
# Lemma 9

For `L^{-1/3} ≤ β ≤ 1`, `B ∣ n!` with `T/2 ≤ log B ≤ T` and prime factors in `[n^β, n/4]`, and
`20` distinct primes `t_i ∈ (n/2, n]`: there are `U M ∣ B` with `log M ≥ T/8` and a set `Σ` of
integers `≤ e^{2T}` whose residues modulo `UM` cover a coset of `U ℤ/UMℤ`, each a sum of
`O(L log(2/β))` distinct divisors of `n#` whose only prime factor above `n/2` is one of the `t_i`.

Proof (paper, Section 8): `S` from `many`; `U, M, a₀, S', E` from `trim` with
`δ = β/12`; `Σ = ∑_{i=1}^{20} t_i C_i S'` with `C_i ∈ multC n β`. For each half (`i ≤ 10`,
`i > 10`), `hybrid` over the prime-power blocks of `M` with `avg_tvExcess_le_primePow`
(`α(p^j) = p^{-(1-δ)j}`, `ρ(p^j) = p^{-1/3} p^{-jβ/6}` from `atom`) gives
`H_{p^j} ≤ p^{-3} p^{-8δj}` and total error `O(∑_{p ≥ n^β} p^{-3/2}) < 1/2`. Two halves covering
more than half of `ℤ/M` each cover everything; `S' ≡ a₀ + U E` gives the coset.
-/

@[expose] public section

open Finset Real

namespace ShortSums

namespace CosetSumsAux

/-- `8 (1 + x³) ≤ e^{x/96}` for `x ≥ 2·10¹⁰`. -/
theorem key_poly {x : ℝ} (hx : 2 * 10 ^ 10 ≤ x) : 8 * (1 + x ^ 3) ≤ Real.exp (x / 96) := by
  set y := x / 96 with hy
  have hy0 : 2 * 10 ^ 8 ≤ y := by rw [hy]; linarith
  have hexp := Real.pow_div_factorial_le_exp y (le_trans (by norm_num) hy0) 4
  have hx' : x = 96 * y := by rw [hy]; ring
  rw [hx']
  have h3 : 1 ≤ y ^ 3 := one_le_pow₀ (by linarith)
  have h4 : 2 * 10 ^ 8 * y ^ 3 ≤ y ^ 4 := by
    rw [pow_succ y 3, mul_comm (y ^ 3) y]
    exact mul_le_mul_of_nonneg_right hy0 (by positivity)
  norm_num [Nat.factorial] at hexp
  nlinarith

/-- `8 (1 + L) ≤ e^{L^{1/3}/96}` for `L = log n` and large `n`. -/
theorem eventually_key : ∃ N : ℕ, ∀ n ≥ N,
    8 * (1 + Real.log n) ≤ Real.exp (Real.log n ^ (1 / 3 : ℝ) / 96) := by
  refine ⟨⌈Real.exp ((2 * 10 ^ 10) ^ 3)⌉₊, fun n hn => ?_⟩
  have hn' : Real.exp ((2 * 10 ^ 10) ^ 3) ≤ n := (Nat.ceil_le).1 hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn'
  have hL : ((2 * 10 ^ 10) ^ 3 : ℝ) ≤ Real.log n := (Real.le_log_iff_exp_le hnpos).2 hn'
  have hL0 : 0 ≤ Real.log n := le_trans (by positivity) hL
  have hx3 : (Real.log n ^ (1 / 3 : ℝ)) ^ 3 = Real.log n := by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hL0 (by norm_num)
  have hx0 : 0 ≤ Real.log n ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0 _
  have hx : 2 * 10 ^ 10 ≤ Real.log n ^ (1 / 3 : ℝ) := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) hx0 (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  calc 8 * (1 + Real.log n) = 8 * (1 + (Real.log n ^ (1 / 3 : ℝ)) ^ 3) := by rw [hx3]
    _ ≤ _ := key_poly hx

/-- `20 n ≤ e^{T/2}` for large `n`. -/
theorem eventually_size : ∃ N : ℕ, ∀ n ≥ N, 20 * (n : ℝ) ≤ Real.exp (bigT n / 2) := by
  refine ⟨2 * 10 ^ 14, fun n hn => ?_⟩
  have hn' : (2 * 10 ^ 14 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.quadratic_le_exp_of_nonneg (x := bigT n / 2) (by unfold bigT; positivity)
  unfold bigT at h ⊢
  nlinarith [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) n)]

/-- From `L^{-1/3} ≤ β` and `eventually_key`: `8 (1 + L) ≤ p^{β/96}` for `p ≥ n^β`. -/
theorem key_rpow {n : ℕ} {β p : ℝ} (hn : 1 < n) (hβ : Real.log n ^ (-(1 / 3 : ℝ)) ≤ β)
    (hA : 8 * (1 + Real.log n) ≤ Real.exp (Real.log n ^ (1 / 3 : ℝ) / 96))
    (hp : (n : ℝ) ^ β ≤ p) : 8 * (1 + Real.log n) ≤ p ^ (β / 96) := by
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hx3 : (Real.log n ^ (1 / 3 : ℝ)) ^ 3 = Real.log n := by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hL.le (by norm_num)
  set x := Real.log n ^ (1 / 3 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hL _
  have hβx : x⁻¹ ≤ β := by rwa [Real.rpow_neg hL.le] at hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (inv_pos.2 hx0) hβx
  have h1 : 1 ≤ β * x := by
    have := mul_le_mul_of_nonneg_right hβx hx0.le
    rwa [inv_mul_cancel₀ hx0.ne'] at this
  have h1' : 1 ≤ (β * x) * (β * x) := by nlinarith
  have h2 : x ≤ Real.log n * (β * (β / 96)) * 96 := by
    rw [← hx3]
    have : x * 1 ≤ x * ((β * x) * (β * x)) := mul_le_mul_of_nonneg_left h1' hx0.le
    nlinarith
  have hnpos : (0 : ℝ) < n := by positivity
  calc 8 * (1 + Real.log n) ≤ Real.exp (x / 96) := hA
    _ ≤ Real.exp (Real.log n * (β * (β / 96))) := Real.exp_le_exp.2 (by linarith)
    _ = ((n : ℝ) ^ β) ^ (β / 96) := by
        rw [← Real.rpow_mul hnpos.le, Real.rpow_def_of_pos hnpos]
    _ ≤ p ^ (β / 96) := Real.rpow_le_rpow (by positivity) hp (by positivity)

/-- `⌊C a b⌋₊ ≤ max C 0 · a · b` for `a, b ≥ 0`. -/
theorem floor_le_max {C a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (⌊C * a * b⌋₊ : ℝ) ≤ max C 0 * a * b := by
  rcases le_or_gt 0 C with hC | hC
  · rw [max_eq_left hC]
    exact Nat.floor_le (by positivity)
  · rw [max_eq_right hC.le, zero_mul, zero_mul,
      Nat.floor_of_nonpos (by nlinarith [mul_nonneg ha hb])]
    simp

/-- One summand of the bound of `avg_tvExcess_le_primePow`: `H_{p^j} ≤ p^{-3} p^{-8δj}`. -/
theorem term_le {P β : ℝ} (hP : 1 < P) (hβ : 0 ≤ β) (j : ℕ) :
    P ^ j * P ^ (-(1 - β / 12) * (j : ℝ)) *
      ∏ _i : Fin 9, min 1 (P ^ j * P ^ (-(1 - β / 12) * (j : ℝ)) *
        (P ^ (-(1 / 3 : ℝ)) * (P ^ j) ^ (-(β / 6)))) ≤
    Real.exp (-3 * Real.log P) * Real.exp (-(2 * β / 3) * Real.log P) ^ j := by
  have hP0 : 0 < P := by linarith
  have hl : 0 < Real.log P := Real.log_pos hP
  have e1 : P ^ j = Real.exp (Real.log P * j) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hP0]
  have e3 : (P ^ j) ^ (-(β / 6)) = Real.exp (Real.log P * j * (-(β / 6))) := by
    rw [Real.rpow_def_of_pos (pow_pos hP0 j), Real.log_pow, mul_comm (j : ℝ)]
  have hA : P ^ j * P ^ (-(1 - β / 12) * (j : ℝ)) = Real.exp (Real.log P * j * (β / 12)) := by
    rw [e1, Real.rpow_def_of_pos hP0, ← Real.exp_add]
    congr 1
    ring
  have hX : P ^ j * P ^ (-(1 - β / 12) * (j : ℝ)) * (P ^ (-(1 / 3 : ℝ)) * (P ^ j) ^ (-(β / 6))) =
      Real.exp (-(Real.log P / 3) - Real.log P * j * (β / 12)) := by
    rw [hA, e3, Real.rpow_def_of_pos hP0, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hle : -(Real.log P / 3) - Real.log P * j * (β / 12) ≤ 0 := by
    have : 0 ≤ Real.log P * j * (β / 12) := by positivity
    linarith
  rw [hX, hA, min_eq_right (Real.exp_le_one_iff.2 hle), Fin.prod_const, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply le_of_eq
  congr 1
  push_cast
  ring

/-- The sum of the bounds over `1 ≤ j ≤ ℓ` is at most `2 / p³`. -/
theorem sum_terms_le {P β : ℝ} (hP : 1 < P) (hβ : 0 ≤ β)
    (h2 : Real.exp (-(2 * β / 3) * Real.log P) ≤ 1 / 2) (ℓ : ℕ) :
    ∑ j ∈ Icc 1 ℓ, P ^ j * P ^ (-(1 - β / 12) * (j : ℝ)) *
      ∏ _i : Fin 9, min 1 (P ^ j * P ^ (-(1 - β / 12) * (j : ℝ)) *
        (P ^ (-(1 / 3 : ℝ)) * (P ^ j) ^ (-(β / 6)))) ≤ 2 / P ^ 3 := by
  have hP0 : 0 < P := by linarith
  calc _ ≤ ∑ j ∈ Icc 1 ℓ, Real.exp (-3 * Real.log P) * (1 / 2 : ℝ) ^ j := by
        refine sum_le_sum fun j _ => (term_le hP hβ j).trans ?_
        gcongr
    _ ≤ ∑ j ∈ range (ℓ + 1), Real.exp (-3 * Real.log P) * (1 / 2 : ℝ) ^ j := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro j hj
        rw [mem_Icc] at hj
        rw [mem_range]
        omega
    _ ≤ Real.exp (-3 * Real.log P) * 2 := by
        rw [← mul_sum]
        gcongr
        exact sum_geometric_two_le _
    _ = 2 / P ^ 3 := by
        rw [show -3 * Real.log P = -Real.log (P ^ 3) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_neg, Real.exp_log (by positivity)]
        ring

/-- `√(2/p³) ≤ 1/(4Kp)` when `8K ≤ √p`. -/
theorem sqrt_le_of_key {P K : ℝ} (hP : 0 < P) (hK : 0 < K) (h : 8 * K ≤ Real.sqrt P) :
    Real.sqrt (2 / P ^ 3) ≤ 1 / (4 * K * P) := by
  have hP' : 64 * K ^ 2 ≤ P := by
    have h' := mul_le_mul h h (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hP.le] at h'
    nlinarith
  rw [← Real.sqrt_sq (show 0 ≤ 1 / (4 * K * P) by positivity)]
  apply Real.sqrt_le_sqrt
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 32 * K ^ 2 * P ^ 2 ≤ P * P ^ 2 := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

/-- The total error over the blocks is less than `1/2`. -/
theorem sum_err_lt {n r : ℕ} (p : Fin r → ℕ) (hp : StrictMono p) (hp1 : ∀ j, 1 ≤ p j)
    (hpn : ∀ j, p j ≤ n) (hK : ∀ j, 8 * (1 + Real.log n) ≤ Real.sqrt (p j)) :
    ∑ j, Real.sqrt (2 / (p j : ℝ) ^ 3) < 1 / 2 := by
  have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hK0 : 0 < 1 + Real.log n := by linarith
  have hharm : ∑ j, (1 / (p j : ℝ)) ≤ 1 + Real.log n := by
    calc ∑ j, (1 / (p j : ℝ)) = ∑ m ∈ univ.image p, (1 / (m : ℝ)) := by
          rw [sum_image (fun a _ b _ h => hp.injective h)]
      _ ≤ ∑ m ∈ Icc 1 n, (1 / (m : ℝ)) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m hm
          obtain ⟨j, _, rfl⟩ := mem_image.1 hm
          exact mem_Icc.2 ⟨hp1 j, hpn j⟩
      _ = harmonic n := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          simp [one_div]
      _ ≤ 1 + Real.log n := harmonic_le_one_add_log n
  calc ∑ j, Real.sqrt (2 / (p j : ℝ) ^ 3)
      ≤ ∑ j, 1 / (4 * (1 + Real.log n)) * (1 / (p j : ℝ)) := by
        refine sum_le_sum fun j _ => ?_
        have hpj : (0 : ℝ) < p j := by exact_mod_cast hp1 j
        refine (sqrt_le_of_key hpj hK0 (hK j)).trans (le_of_eq ?_)
        field_simp
    _ = 1 / (4 * (1 + Real.log n)) * ∑ j, (1 / (p j : ℝ)) := by rw [mul_sum]
    _ ≤ 1 / (4 * (1 + Real.log n)) * (1 + Real.log n) := by gcongr
    _ < 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
        linarith

/-- The total-variation excess vanishes if one of the sets is empty (as `x / 0 = 0`). -/
theorem tvExcess_eq_zero {q : ℕ} [NeZero q] {s : ℕ} (c : Fin s → ℤ)
    (T : Fin s → Finset (ZMod q)) (i : Fin s) (hi : T i = ∅) : tvExcess q c T = 0 := by
  have h0 : ∏ i, ((T i).card : ℝ) = 0 := Finset.prod_eq_zero (mem_univ i) (by simp [hi])
  unfold tvExcess
  rw [h0]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [div_zero, zero_sub]
  exact max_eq_left (neg_nonpos.2 (by positivity))

/-- Multiplication by `t`, a unit modulo `p`, preserves the fibre bounds. -/
theorem fibre_image (p j t : ℕ) (C : Finset ℕ) (ht : Nat.Coprime t p) (ht0 : 0 < t) (r : ℝ)
    (hC : ∀ v : ZMod (p ^ j),
      ((C.filter (fun c : ℕ => (c : ZMod (p ^ j)) = v)).card : ℝ) ≤ r * C.card)
    (v : ZMod (p ^ j)) :
    ((((C.image (fun c => ((t * c : ℕ) : ℤ))).filter
      (fun γ : ℤ => (γ : ZMod (p ^ j)) = v)).card : ℕ) : ℝ) ≤
      r * (C.image (fun c => ((t * c : ℕ) : ℤ))).card := by
  have hinj : Set.InjOn (fun c => ((t * c : ℕ) : ℤ)) C := by
    intro a _ b _ h
    simp only [Nat.cast_inj] at h
    exact Nat.eq_of_mul_eq_mul_left ht0 h
  rw [card_image_of_injOn hinj, filter_image]
  refine le_trans (Nat.cast_le.2 card_image_le) ?_
  set u := ZMod.unitOfCoprime t (ht.pow_right j)
  have hu : ((u : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) = t := ZMod.coe_unitOfCoprime t _
  have hfil : C.filter (fun c => (((t * c : ℕ) : ℤ) : ZMod (p ^ j)) = v) =
      C.filter (fun c : ℕ =>
        (c : ZMod (p ^ j)) = ((u⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * v) := by
    refine filter_congr fun c _ => ?_
    push_cast
    rw [← hu]
    constructor
    · intro h
      rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
    · intro h
      rw [h, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hfil]
  exact hC _

/-- The average excess at one block `p^ℓ`, for multipliers `t_i c` with `c ∈ C`. -/
theorem block_bound (p ℓ : ℕ) [Fact p.Prime] [NeZero (p ^ ℓ)] (β : ℝ) (hβ : 0 ≤ β)
    (h2 : Real.exp (-(2 * β / 3) * Real.log p) ≤ 1 / 2)
    (T : Fin 10 → Finset (ZMod (p ^ ℓ))) (hT : ∀ i, SpreadAt (β / 12) p ℓ (T i))
    (C : Finset ℕ) (hC : C.Nonempty)
    (hρ : ∀ j ∈ Icc 1 ℓ, ∀ v : ZMod (p ^ j),
      ((C.filter (fun c : ℕ => (c : ZMod (p ^ j)) = v)).card : ℝ) ≤
        (p : ℝ) ^ (-(1 / 3 : ℝ)) * ((p : ℝ) ^ j) ^ (-(β / 6)) * C.card)
    (hCp : ∀ c ∈ C, Nat.Coprime c p)
    (t : Fin 10 → ℕ) (ht : ∀ i, Nat.Coprime (t i) p) (ht0 : ∀ i, 0 < t i) :
    avg (Fintype.piFinset fun i => C.image (fun c => ((t i * c : ℕ) : ℤ)))
      (fun c => tvExcess (p ^ ℓ) c T) ≤ Real.sqrt (2 / (p : ℝ) ^ 3) := by
  have hp : p.Prime := Fact.out
  by_cases hTne : ∀ i, (T i).Nonempty
  · have h0 : ∀ γ ∈ C.image (fun c => ((t 0 * c : ℕ) : ℤ)), ¬ (p : ℤ) ∣ γ := by
      intro γ hγ hdvd
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hγ
      rw [Int.natCast_dvd_natCast] at hdvd
      exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
        (Nat.Coprime.symm (Nat.Coprime.mul_left (ht 0) (hCp c hc))) hdvd)
    have hmain := avg_tvExcess_le_primePow p ℓ (s := 9) T hTne
      (fun _ j => (p : ℝ) ^ (-(1 - β / 12) * (j : ℝ))) (fun i => hT i)
      (fun i => C.image (fun c => ((t i * c : ℕ) : ℤ))) (fun i => hC.image _) h0
      (fun _ j => (p : ℝ) ^ (-(1 / 3 : ℝ)) * ((p : ℝ) ^ j) ^ (-(β / 6)))
      (fun i j hj v => fibre_image p j (t i) C (ht i) (ht0 i) _ (hρ j hj) v)
    exact hmain.trans (Real.sqrt_le_sqrt (sum_terms_le (by exact_mod_cast hp.one_lt) hβ h2 ℓ))
  · push Not at hTne
    obtain ⟨i, hi⟩ := hTne
    have : ∀ c, tvExcess (p ^ ℓ) c T = 0 := fun c =>
      tvExcess_eq_zero c T i hi
    simp only [this, avg, sum_const_zero, zero_div]
    positivity

/-- Some element is above the average. -/
theorem exists_lt_of_lt_avg {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {f : ι → ℝ} {x : ℝ}
    (h : x < avg S f) : ∃ i ∈ S, x < f i := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have : avg S f ≤ x := by
    unfold avg
    rw [div_le_iff₀ (by exact_mod_cast hS.card_pos)]
    calc ∑ i ∈ S, f i ≤ ∑ _i ∈ S, x := sum_le_sum hcon
      _ = x * S.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- One half: ten multipliers `t_i c_i` with `c_i ∈ C` whose sumset covers more than half of
`ℤ/M`. -/
theorem half (β : ℝ) (hβ : 0 ≤ β) (bl : Blocks)
    (E : Finset ((i : Fin bl.r) → ZMod (bl.p i ^ bl.k i)))
    (hE : HasShape (fun i T => SpreadAt (β / 12) (bl.p i) (bl.k i) T) E)
    (C : Finset ℕ) (hC : C.Nonempty)
    (hρ : ∀ j, ∀ j' ∈ Icc 1 (bl.k j), ∀ v : ZMod (bl.p j ^ j'),
      ((C.filter (fun c : ℕ => (c : ZMod (bl.p j ^ j')) = v)).card : ℝ) ≤
        (bl.p j : ℝ) ^ (-(1 / 3 : ℝ)) * ((bl.p j : ℝ) ^ j') ^ (-(β / 6)) * C.card)
    (hCp : ∀ j, ∀ c ∈ C, Nat.Coprime c (bl.p j))
    (h2 : ∀ j, Real.exp (-(2 * β / 3) * Real.log (bl.p j)) ≤ 1 / 2)
    (hsum : ∑ j, Real.sqrt (2 / (bl.p j : ℝ) ^ 3) < 1 / 2)
    (t : Fin 10 → ℕ) (ht : ∀ i j, Nat.Coprime (t i) (bl.p j)) (ht0 : ∀ i, 0 < t i) :
    ∃ m : Fin 10 → ℕ, (∀ i, m i ∈ C) ∧
      (bl.modulus : ℝ) / 2 < (sumset (fun j => bl.p j ^ bl.k j)
        (fun i => ((t i * m i : ℕ) : ℤ)) (fun _ => E)).card := by
  have : ∀ j, NeZero (bl.p j ^ bl.k j) := fun j => ⟨pow_ne_zero _ (bl.prime j).ne_zero⟩
  set Γ : Fin 10 → Finset ℤ := fun i => C.image (fun c => ((t i * c : ℕ) : ℤ)) with hΓ
  have hΓne : ∀ i, (Γ i).Nonempty := fun i => hC.image _
  have hhyb := hybrid (fun j => bl.p j ^ bl.k j)
    (fun _ j T => SpreadAt (β / 12) (bl.p j) (bl.k j) T) (fun _ => E) (fun _ => hE) Γ hΓne
    (fun j => Real.sqrt (2 / (bl.p j : ℝ) ^ 3)) (fun j T hT => by
      have : Fact (bl.p j).Prime := ⟨bl.prime j⟩
      exact block_bound (bl.p j) (bl.k j) β hβ (h2 j) T hT C hC (hρ j) (hCp j) t
        (fun i => ht i j) ht0)
  have hM : (0 : ℝ) < bl.modulus := by
    have : 0 < bl.modulus := Finset.prod_pos fun j _ => pow_pos (bl.prime j).pos _
    exact_mod_cast this
  have hprod : ∏ j, ((bl.p j ^ bl.k j : ℕ) : ℝ) = bl.modulus := by
    rw [Blocks.modulus, Nat.cast_prod]
  rw [hprod] at hhyb
  have hlt : (bl.modulus : ℝ) / 2 < avg (Fintype.piFinset Γ)
      (fun c => ((sumset (fun j => bl.p j ^ bl.k j) c fun _ => E).card : ℝ)) := by
    nlinarith
  obtain ⟨c, hc, hcgt⟩ := exists_lt_of_lt_avg (Fintype.piFinset_nonempty.2 hΓne) hlt
  have : ∀ i, ∃ m ∈ C, ((t i * m : ℕ) : ℤ) = c i := fun i =>
    mem_image.1 (Fintype.mem_piFinset.1 hc i)
  choose m hmC hm using this
  refine ⟨m, hmC, ?_⟩
  have hcm : c = fun i => ((t i * m i : ℕ) : ℤ) := funext fun i => (hm i).symm
  rw [hcm] at hcgt
  exact hcgt

/-- `coords` is additive. -/
theorem coords_add (bl : Blocks) (x y : ℤ) : bl.coords (x + y) = bl.coords x + bl.coords y := by
  funext j
  simp [Blocks.coords]

/-- `coords` of a `ℤ`-linear combination. -/
theorem coords_sum (bl : Blocks) {ι : Type*} (s : Finset ι) (c x : ι → ℤ) :
    bl.coords (∑ i ∈ s, c i * x i) = ∑ i ∈ s, c i • bl.coords (x i) := by
  funext j
  simp [Blocks.coords, Finset.sum_apply]

/-- The Chinese remainder theorem for the blocks. -/
theorem dvd_of_coords_eq (bl : Blocks) {x y : ℤ} (h : bl.coords x = bl.coords y) :
    (bl.modulus : ℤ) ∣ y - x := by
  have hd : ∀ j, ((bl.p j ^ bl.k j : ℕ) : ℤ) ∣ y - x := fun j =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub x y _).1 (congrFun h j)
  have hc : Pairwise fun i j =>
      IsCoprime ((bl.p i ^ bl.k i : ℕ) : ℤ) ((bl.p j ^ bl.k j : ℕ) : ℤ) := by
    intro i j hij
    exact Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow _ _
      ((Nat.coprime_primes (bl.prime i) (bl.prime j)).mpr (bl.mono.injective.ne hij)))
  rw [Blocks.modulus, Nat.cast_prod]
  exact Fintype.prod_dvd_of_coprime hc hd

/-- Two sumsets each covering more than half of `ℤ/M` cover `ℤ/M` together. -/
theorem cover (bl : Blocks) (X : Finset ℤ) (c0 c1 : Fin 10 → ℤ)
    (h0 : (bl.modulus : ℝ) / 2 <
      (sumset (fun j => bl.p j ^ bl.k j) c0 (fun _ => X.image bl.coords)).card)
    (h1 : (bl.modulus : ℝ) / 2 <
      (sumset (fun j => bl.p j ^ bl.k j) c1 (fun _ => X.image bl.coords)).card)
    (w : ℤ) :
    ∃ x0 x1 : Fin 10 → ℤ, (∀ i, x0 i ∈ X) ∧ (∀ i, x1 i ∈ X) ∧
      (bl.modulus : ℤ) ∣ (∑ i, c0 i * x0 i + ∑ i, c1 i * x1 i) - w := by
  have : ∀ i, NeZero (bl.p i ^ bl.k i) := fun i => ⟨pow_ne_zero _ (bl.prime i).ne_zero⟩
  set A0 := sumset (fun j => bl.p j ^ bl.k j) c0 (fun _ => X.image bl.coords) with hA0
  set A1 := sumset (fun j => bl.p j ^ bl.k j) c1 (fun _ => X.image bl.coords) with hA1
  set A1' := A1.image (fun a => bl.coords w - a) with hA1'
  have hcard : A1'.card = A1.card := card_image_of_injective _ (sub_right_injective)
  have huniv : (univ : Finset ((i : Fin bl.r) → ZMod (bl.p i ^ bl.k i))).card = bl.modulus := by
    rw [card_univ, Fintype.card_pi]
    simp [ZMod.card, Blocks.modulus]
  have hne : (A0 ∩ A1').Nonempty := by
    refine inter_nonempty_of_card_lt_card_add_card (subset_univ _) (subset_univ _) ?_
    rw [huniv, hcard]
    have : (bl.modulus : ℝ) < A0.card + A1.card := by linarith
    exact_mod_cast this
  obtain ⟨a, ha⟩ := hne
  rw [mem_inter] at ha
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨b, hb, rfl⟩ := mem_image.1 ha1
  obtain ⟨e0, he0, hea⟩ := mem_image.1 ha0
  obtain ⟨e1, he1, heb⟩ := mem_image.1 hb
  have hx0 : ∀ i, ∃ x ∈ X, bl.coords x = e0 i := fun i =>
    mem_image.1 (Fintype.mem_piFinset.1 he0 i)
  have hx1 : ∀ i, ∃ x ∈ X, bl.coords x = e1 i := fun i =>
    mem_image.1 (Fintype.mem_piFinset.1 he1 i)
  choose x0 hx0X hx0 using hx0
  choose x1 hx1X hx1 using hx1
  refine ⟨x0, x1, hx0X, hx1X, dvd_of_coords_eq bl ?_⟩
  rw [coords_add, coords_sum, coords_sum]
  simp only [hx0, hx1]
  rw [hea, heb]
  abel

/-- The multipliers divide `(n/2)#` and their prime factors exceed `n/3`. -/
theorem multC_facts {n : ℕ} {β : ℝ} {c : ℕ} (hc : c ∈ multC n β) :
    c ∣ primorial (n / 2) ∧ ∀ q, q.Prime → q ∣ c → n / 3 < q := by
  obtain ⟨I, hI, rfl⟩ := mem_image.1 hc
  have hIsub := (mem_powersetCard.1 hI).1
  constructor
  · rw [primorial_eq_prod_primesLE]
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have := mem_primesIoc.1 (hIsub hp)
    exact Nat.mem_primesLE.2 ⟨this.2.1, this.2.2⟩
  · intro q hq hqd
    obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd hqd
    have := mem_primesIoc.1 (hIsub hp)
    rw [(Nat.prime_dvd_prime_iff_eq hq this.2.2).1 hqp]
    exact this.1

/-- The prime factors of `t m d` above `n/2`, and divisibility into `n#`. -/
theorem term_facts {n t m d : ℕ} (ht : t.Prime ∧ n / 2 < t ∧ t ≤ n)
    (hm : m ∣ primorial (n / 2) ∧ ∀ q, q.Prime → q ∣ m → n / 3 < q)
    (hd : d ∣ primorial (n / 4)) :
    t * m * d ∣ primorial n ∧ ∀ q, q.Prime → q ∣ t * m * d → n / 2 < q → q = t := by
  have h43 : n / 4 ≤ n / 3 := Nat.div_le_div_left (by norm_num) (by norm_num)
  have h42 : n / 4 ≤ n / 2 := Nat.div_le_div_left (by norm_num) (by norm_num)
  have hmle : ∀ q, q.Prime → q ∣ m → q ≤ n / 2 := fun q hq hqm =>
    hq.dvd_primorial_iff.1 (hqm.trans hm.1)
  have hdle : ∀ q, q.Prime → q ∣ d → q ≤ n / 4 := fun q hq hqd =>
    hq.dvd_primorial_iff.1 (hqd.trans hd)
  constructor
  · have htm : Nat.Coprime t m := (Nat.Prime.coprime_iff_not_dvd ht.1).2 fun h => by
      have := hmle t ht.1 h
      omega
    have htd : Nat.Coprime t d := (Nat.Prime.coprime_iff_not_dvd ht.1).2 fun h => by
      have := hdle t ht.1 h
      omega
    have hmd : Nat.Coprime m d := Nat.coprime_of_dvd fun q hq hqm hqd => by
      have h1 := hm.2 q hq hqm
      have h2 := hdle q hq hqd
      omega
    have ht' : t ∣ primorial n := by
      rw [primorial_eq_prod_primesLE]
      exact dvd_prod_of_mem _ (Nat.mem_primesLE.2 ⟨ht.2.2, ht.1⟩)
    have hm' : m ∣ primorial n := hm.1.trans (primorial_dvd_primorial (Nat.div_le_self _ _))
    have hd' : d ∣ primorial n := hd.trans (primorial_dvd_primorial (Nat.div_le_self _ _))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left htd hmd)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd htm ht' hm') hd'
  · intro q hq hqd hqn
    rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
    · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hq ht.1).1 h
      · have := hmle q hq h
        omega
    · have := hdle q hq h
      omega

/-- The representation of `∑ t_i m_i s_i` as a sum of distinct divisors of `n#`. -/
theorem rep {n K k : ℕ} (t m s : Fin k → ℕ) (ht : Function.Injective t)
    (htp : ∀ i, (t i).Prime ∧ n / 2 < t i ∧ t i ≤ n)
    (hm : ∀ i, m i ∣ primorial (n / 2) ∧ ∀ q, q.Prime → q ∣ m i → n / 3 < q)
    (hs : ∀ i, SumDiv (primorial (n / 4)) (s i) K) :
    ∃ Zz : Finset ℕ, Zz ⊆ (primorial n).divisors ∧ ∑ u ∈ Zz, u = ∑ i, t i * m i * s i ∧
      Zz.card ≤ k * K ∧ ∀ u ∈ Zz, ∃ i, t i ∣ u ∧ ∀ p ∈ u.primeFactors, n / 2 < p → p = t i := by
  choose Z hZsub hZsum hZcard using hs
  have hmpos : ∀ i, 0 < m i := fun i => Nat.pos_of_dvd_of_pos (hm i).1 (primorial_pos _)
  have htm : ∀ i, 0 < t i * m i := fun i => Nat.mul_pos (htp i).1.pos (hmpos i)
  have hdZ : ∀ i, ∀ d ∈ Z i, d ∣ primorial (n / 4) := fun i d hd =>
    (Nat.mem_divisors.1 (hZsub i hd)).1
  set F : Fin k → Finset ℕ := fun i => (Z i).image (fun d => t i * m i * d) with hF
  have hmemF : ∀ i, ∀ u ∈ F i, t i ∣ u ∧ u ∣ primorial n ∧
      ∀ q, q.Prime → q ∣ u → n / 2 < q → q = t i := by
    intro i u hu
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hu
    have := term_facts (htp i) (hm i) (hdZ i d hd)
    exact ⟨Dvd.intro _ (mul_assoc _ _ _).symm, this.1, this.2⟩
  have hdisj : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint F := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun u hui huj => hij ?_
    obtain ⟨h1, -, h3⟩ := hmemF i u hui
    obtain ⟨h1', -, -⟩ := hmemF j u huj
    exact ht (h3 (t j) (htp j).1 h1' (htp j).2.1).symm
  refine ⟨univ.biUnion F, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, -, hu⟩ := mem_biUnion.1 hu
    exact Nat.mem_divisors.2 ⟨(hmemF i u hu).2.1, (primorial_pos n).ne'⟩
  · rw [sum_biUnion hdisj]
    refine sum_congr rfl fun i _ => ?_
    rw [hF, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (htm i) h), ← mul_sum,
      hZsum i]
  · calc (univ.biUnion F).card ≤ ∑ i, (F i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin k, K := sum_le_sum fun i _ => card_image_le.trans (hZcard i)
      _ = k * K := by simp
  · intro u hu
    obtain ⟨i, -, hu⟩ := mem_biUnion.1 hu
    obtain ⟨h1, -, h3⟩ := hmemF i u hu
    exact ⟨i, h1, fun p hp hpn => h3 p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) hpn⟩

/-- The size bound `z ≤ e^{2T}`. -/
theorem size_le {n B k : ℕ} {T : ℝ} (hT : 0 ≤ T) (hk : (k : ℝ) * n ≤ Real.exp (T / 2))
    (hB : (B : ℝ) ≤ Real.exp T) (t m s : Fin k → ℕ) (ht : ∀ i, t i ≤ n)
    (hm : ∀ i, (m i : ℝ) ≤ Real.exp (T / 100)) (hs : ∀ i, s i ≤ B) :
    ((∑ i, t i * m i * s i : ℕ) : ℝ) ≤ Real.exp (2 * T) := by
  push_cast
  calc ∑ i, (t i : ℝ) * m i * s i ≤ ∑ _i : Fin k, (n : ℝ) * Real.exp (T / 100) * Real.exp T := by
        refine sum_le_sum fun i _ => ?_
        have h1 : (t i : ℝ) ≤ n := by exact_mod_cast ht i
        have h3 : (s i : ℝ) ≤ Real.exp T := le_trans (by exact_mod_cast hs i) hB
        gcongr
        exact hm i
    _ = (k : ℝ) * n * Real.exp (T / 100) * Real.exp T := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ Real.exp (T / 2) * Real.exp (T / 100) * Real.exp T := by gcongr
    _ = Real.exp (T / 2 + T / 100 + T) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (2 * T) := Real.exp_le_exp.2 (by linarith)

/-- `trim` for a set of integers in `[1, B]` (shift by one). -/
theorem trim_shift (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 12) (B : ℕ) (hB : 1 < B)
    (hp : ∀ p ∈ B.primeFactors, 1 + Real.log p ≤ (p : ℝ) ^ (δ / 8))
    (S : Finset ℕ) (hSB : ∀ s ∈ S, 1 ≤ s ∧ s ≤ B)
    (hS : (1 - δ / 20) * Real.log B ≤ Real.log S.card) :
    ∃ (U : ℕ) (bl : Blocks) (a₀ : ℤ), 0 < U ∧ U * bl.modulus ∣ B ∧
      Real.log B / 4 ≤ Real.log bl.modulus ∧
      ∃ S' ⊆ S, (∀ s ∈ S', (U : ℤ) ∣ (s : ℤ) - a₀) ∧
        HasShape (fun i T => SpreadAt δ (bl.p i) (bl.k i) T)
          (S'.image (fun s : ℕ => bl.coords (((s : ℤ) - a₀) / (U : ℤ)))) := by
  have hinj : Set.InjOn (fun s : ℕ => s - 1) S := by
    intro a ha b hb h
    have := (hSB a ha).1
    have := (hSB b hb).1
    simp only at h
    omega
  have hcard : (S.image (fun s : ℕ => s - 1)).card = S.card := card_image_of_injOn hinj
  have hlt : ∀ s ∈ S.image (fun s : ℕ => s - 1), s < B := by
    intro s hs
    obtain ⟨s', hs', rfl⟩ := mem_image.1 hs
    have := hSB s' hs'
    omega
  obtain ⟨U, bl, a₀, hU, hUM, hM, S'', hS''sub, hdiv, hshape⟩ :=
    trim δ hδ hδ' B hB hp (S.image (fun s : ℕ => s - 1)) hlt (by rwa [hcard])
  refine ⟨U, bl, a₀ + 1, hU, hUM, hM, S''.image (fun s => s + 1), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨s'', hs'', rfl⟩ := mem_image.1 hs
    obtain ⟨s', hs', rfl⟩ := mem_image.1 (hS''sub hs'')
    have := (hSB s' hs').1
    rwa [Nat.sub_add_cancel this]
  · intro s hs
    obtain ⟨s'', hs'', rfl⟩ := mem_image.1 hs
    have := hdiv s'' hs''
    push_cast
    rwa [show (s'' : ℤ) + 1 - (a₀ + 1) = s'' - a₀ by ring]
  · rw [image_image]
    convert hshape using 2
    funext s
    simp only [Function.comp_apply]
    push_cast
    rw [show (s : ℤ) + 1 - (a₀ + 1) = s - a₀ by ring]

/-- Assembly: the set `Σ`, its representations, and the coset. -/
theorem assemble {n : ℕ} {β C₃ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsize : 20 * (n : ℝ) ≤ Real.exp (bigT n / 2))
    (hCle : ∀ c ∈ multC n β, Real.log c ≤ bigT n / 100)
    {B : ℕ} (hBT : (B : ℝ) ≤ Real.exp (bigT n))
    {t : Fin 20 → ℕ} (ht : Function.Injective t)
    (htp : ∀ i, (t i).Prime ∧ n / 2 < t i ∧ t i ≤ n)
    {S : Finset ℕ} (hS : ∀ z ∈ S, 1 ≤ z ∧ z ≤ B ∧
      SumDiv (primorial (n / 4)) z ⌊C₃ * Real.log n * Real.log (2 / β)⌋₊)
    {U : ℕ} {bl : Blocks} {a₀ : ℤ} (hU : 0 < U) {S' : Finset ℕ} (hS'S : S' ⊆ S)
    (hdiv : ∀ s ∈ S', (U : ℤ) ∣ (s : ℤ) - a₀)
    (m0 m1 : Fin 10 → ℕ) (hm0 : ∀ i, m0 i ∈ multC n β) (hm1 : ∀ i, m1 i ∈ multC n β)
    (hA0 : (bl.modulus : ℝ) / 2 < (sumset (fun j => bl.p j ^ bl.k j)
        (fun i => ((t (Fin.castAdd 10 i) * m0 i : ℕ) : ℤ))
        (fun _ => (S'.image (fun s : ℕ => ((s : ℤ) - a₀) / U)).image bl.coords)).card)
    (hA1 : (bl.modulus : ℝ) / 2 < (sumset (fun j => bl.p j ^ bl.k j)
        (fun i => ((t (Fin.natAdd 10 i) * m1 i : ℕ) : ℤ))
        (fun _ => (S'.image (fun s : ℕ => ((s : ℤ) - a₀) / U)).image bl.coords)).card) :
    ∃ a : ℕ, ∃ Sig : Finset ℕ,
      (∀ z ∈ Sig, (z : ℝ) ≤ Real.exp (2 * bigT n) ∧
        ∃ Zz : Finset ℕ, Zz ⊆ (primorial n).divisors ∧ ∑ u ∈ Zz, u = z ∧
          (Zz.card : ℝ) ≤ (20 * max C₃ 0) * Real.log n * Real.log (2 / β) ∧
          ∀ u ∈ Zz, ∃ i, t i ∣ u ∧ ∀ p ∈ u.primeFactors, n / 2 < p → p = t i) ∧
      ∀ r : ℕ, r ≡ a [MOD U] → ∃ z ∈ Sig, z ≡ r [MOD U * bl.modulus] := by
  set X := S'.image (fun s : ℕ => ((s : ℤ) - a₀) / U) with hX
  set m : Fin 20 → ℕ := Fin.append m0 m1 with hmdef
  have hm : ∀ i, m i ∈ multC n β := by
    intro i
    refine Fin.addCases (m := 10) (n := 10) (fun i => ?_) (fun i => ?_) i
    · rw [hmdef, Fin.append_left]
      exact hm0 i
    · rw [hmdef, Fin.append_right]
      exact hm1 i
  set sc : ℤ := ∑ i, ((t i * m i : ℕ) : ℤ) with hsc
  refine ⟨Int.toNat ((a₀ * sc) % U),
    (Fintype.piFinset (fun _ : Fin 20 => S')).image (fun s => ∑ i, t i * m i * s i), ?_, ?_⟩
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    have hsS : ∀ i, s i ∈ S := fun i => hS'S (Fintype.mem_piFinset.1 hs i)
    constructor
    · refine size_le (by unfold bigT; positivity) (by push_cast; exact hsize) hBT t m s
        (fun i => (htp i).2.2) (fun i => ?_) (fun i => (hS _ (hsS i)).2.1)
      have hpos : 0 < m i := Nat.pos_of_dvd_of_pos (multC_facts (hm i)).1 (primorial_pos _)
      exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).1 (hCle _ (hm i))
    · obtain ⟨Zz, h1, h2, h3, h4⟩ := rep t m s ht htp (fun i => multC_facts (hm i))
        (fun i => (hS _ (hsS i)).2.2)
      refine ⟨Zz, h1, h2, ?_, h4⟩
      have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have hl2 : 0 ≤ Real.log (2 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ0]; linarith)
      calc (Zz.card : ℝ) ≤ ((20 * ⌊C₃ * Real.log n * Real.log (2 / β)⌋₊ : ℕ) : ℝ) := by
            exact_mod_cast h3
        _ = 20 * (⌊C₃ * Real.log n * Real.log (2 / β)⌋₊ : ℝ) := by push_cast; ring
        _ ≤ 20 * (max C₃ 0 * Real.log n * Real.log (2 / β)) := by
            gcongr
            exact floor_le_max hL hl2
        _ = _ := by ring
  · intro r hr
    have hUr : (U : ℤ) ∣ (r : ℤ) - a₀ * sc := by
      have h1 : ((Int.toNat ((a₀ * sc) % U) : ℕ) : ℤ) = (a₀ * sc) % U :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hU.ne'))
      have h2 := Nat.modEq_iff_dvd.1 hr.symm
      rw [h1] at h2
      have h3 : (U : ℤ) ∣ (a₀ * sc) % U - a₀ * sc := by
        rw [Int.emod_def]
        exact ⟨-(a₀ * sc / U), by ring⟩
      have := dvd_add h2 h3
      rwa [show (r : ℤ) - (a₀ * sc) % U + ((a₀ * sc) % U - a₀ * sc) = r - a₀ * sc by ring]
        at this
    obtain ⟨w, hw⟩ := hUr
    obtain ⟨x0, x1, hx0, hx1, hdvd⟩ := cover bl X _ _ hA0 hA1 w
    have hx : ∀ i : Fin 20, ∃ s ∈ S', ((s : ℤ) - a₀) / U = Fin.append x0 x1 i := by
      intro i
      refine Fin.addCases (m := 10) (n := 10) (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact mem_image.1 (hx0 i)
      · rw [Fin.append_right]
        exact mem_image.1 (hx1 i)
    choose s hsS hsx using hx
    refine ⟨∑ i, t i * m i * s i, mem_image_of_mem _ (Fintype.mem_piFinset.2 hsS), ?_⟩
    rw [Nat.modEq_iff_dvd]
    have hs : ∀ i, ((s i : ℕ) : ℤ) = a₀ + U * Fin.append x0 x1 i := fun i => by
      rw [← hsx i, Int.mul_ediv_cancel' (hdiv _ (hsS i))]
      ring
    have hsplit : ∑ i : Fin 20, ((t i * m i : ℕ) : ℤ) * Fin.append x0 x1 i =
        ∑ i, ((t (Fin.castAdd 10 i) * m0 i : ℕ) : ℤ) * x0 i +
          ∑ i, ((t (Fin.natAdd 10 i) * m1 i : ℕ) : ℤ) * x1 i := by
      rw [Fin.sum_univ_add (a := 10) (b := 10)]
      simp only [hmdef, Fin.append_left, Fin.append_right]
    have hz : ((∑ i, t i * m i * s i : ℕ) : ℤ) =
        a₀ * sc + U * ∑ i : Fin 20, ((t i * m i : ℕ) : ℤ) * Fin.append x0 x1 i := by
      rw [hsc, mul_sum, mul_sum, ← sum_add_distrib, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.cast_mul (t i * m i), hs i]
      ring
    rw [hz, hsplit]
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨-k, ?_⟩
    rw [Nat.cast_mul]
    linear_combination hw - (U : ℤ) * hk

/-- The proof of `cosetsums` for a fixed large `n`, given the outputs of `many`, `atom`,
`card_multC_pos`, `multC_le` and the analytic bounds. -/
theorem main {n : ℕ} {β C₃ : ℝ} (hn : 2 ≤ n) (hβ : Real.log n ^ (-(1 / 3 : ℝ)) ≤ β)
    (hβ1 : β ≤ 1)
    (hkey : 8 * (1 + Real.log n) ≤ Real.exp (Real.log n ^ (1 / 3 : ℝ) / 96))
    (hsize : 20 * (n : ℝ) ≤ Real.exp (bigT n / 2))
    (hC : (multC n β).Nonempty)
    (hCle : ∀ c ∈ multC n β, Real.log c ≤ bigT n / 100)
    (hatom : ∀ p j : ℕ, p.Prime → (n : ℝ) ^ β ≤ p → p ≤ n / 4 → 1 ≤ j →
      p ^ j ∣ n.factorial → ∀ v : ZMod (p ^ j),
      ((((multC n β).filter (fun c : ℕ => (c : ZMod (p ^ j)) = v)).card : ℕ) : ℝ) ≤
        (p : ℝ) ^ (-(1 / 3 : ℝ)) * ((p : ℝ) ^ j) ^ (-(β / 6)) * (multC n β).card)
    {B : ℕ} (hBf : B ∣ n.factorial) (hB1 : bigT n / 2 ≤ Real.log B)
    (hB2 : Real.log B ≤ bigT n) (hBp : ∀ p ∈ B.primeFactors, (n : ℝ) ^ β ≤ p ∧ p ≤ n / 4)
    {t : Fin 20 → ℕ} (ht : Function.Injective t)
    (htp : ∀ i, (t i).Prime ∧ n / 2 < t i ∧ t i ≤ n)
    {S : Finset ℕ} (hS : ∀ z ∈ S, 1 ≤ z ∧ z ≤ B ∧
      SumDiv (primorial (n / 4)) z ⌊C₃ * Real.log n * Real.log (2 / β)⌋₊)
    (hScard : (1 - β / 240) * Real.log B ≤ Real.log S.card) :
    ∃ U M a : ℕ, 0 < U ∧ U * M ∣ B ∧ bigT n / 8 ≤ Real.log M ∧
      ∃ Sig : Finset ℕ,
        (∀ z ∈ Sig, (z : ℝ) ≤ Real.exp (2 * bigT n) ∧
          ∃ Zz : Finset ℕ, Zz ⊆ (primorial n).divisors ∧ ∑ u ∈ Zz, u = z ∧
            (Zz.card : ℝ) ≤ (20 * max C₃ 0) * Real.log n * Real.log (2 / β) ∧
            ∀ u ∈ Zz, ∃ i, t i ∣ u ∧ ∀ p ∈ u.primeFactors, n / 2 < p → p = t i) ∧
        ∀ r : ℕ, r ≡ a [MOD U] → ∃ z ∈ Sig, z ≡ r [MOD U * M] := by
  have hLpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hβ
  have hB0 : 0 < B := Nat.pos_of_dvd_of_pos hBf (Nat.factorial_pos n)
  have hT : 0 < bigT n := by
    unfold bigT
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hB : 1 < B := by
    by_contra h
    have : Real.log B ≤ 0 :=
      Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast not_lt.1 h)
    linarith
  have hBT : (B : ℝ) ≤ Real.exp (bigT n) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast hB0)).1 hB2
  have hpkey : ∀ p ∈ B.primeFactors, 8 * (1 + Real.log n) ≤ (p : ℝ) ^ (β / 96) :=
    fun p hp => key_rpow (by omega) hβ hkey (hBp p hp).1
  have hp1 : ∀ p ∈ B.primeFactors, (1 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hpn : ∀ p ∈ B.primeFactors, p ≤ n := fun p hp =>
    le_trans (hBp p hp).2 (Nat.div_le_self _ _)
  have htrim : ∀ p ∈ B.primeFactors, 1 + Real.log p ≤ (p : ℝ) ^ (β / 12 / 8) := by
    intro p hp
    have hlog : Real.log p ≤ Real.log n :=
      Real.log_le_log (by linarith [hp1 p hp]) (by exact_mod_cast hpn p hp)
    rw [show β / 12 / 8 = β / 96 by ring]
    linarith [hpkey p hp]
  obtain ⟨U, bl, a₀, hU, hUM, hM, S', hS'S, hdiv, hshape⟩ :=
    trim_shift (β / 12) (by positivity) (by linarith) B hB htrim S
      (fun s hs => ⟨(hS s hs).1, (hS s hs).2.1⟩)
      (by rw [show β / 12 / 20 = β / 240 by ring]; exact hScard)
  have hdvdM : ∀ j, bl.p j ^ bl.k j ∣ B := fun j =>
    (Finset.dvd_prod_of_mem (fun i => bl.p i ^ bl.k i) (mem_univ j)).trans
      ((dvd_mul_left _ _).trans hUM)
  have hblB : ∀ j, bl.p j ∈ B.primeFactors := fun j => by
    refine Nat.mem_primeFactors.2 ⟨bl.prime j, ?_, hB0.ne'⟩
    exact (dvd_pow_self _ (by have := bl.pos j; omega)).trans (hdvdM j)
  have hρ : ∀ j, ∀ j' ∈ Icc 1 (bl.k j), ∀ v : ZMod (bl.p j ^ j'),
      (((multC n β).filter (fun c : ℕ => (c : ZMod (bl.p j ^ j')) = v)).card : ℝ) ≤
        (bl.p j : ℝ) ^ (-(1 / 3 : ℝ)) * ((bl.p j : ℝ) ^ j') ^ (-(β / 6)) *
          (multC n β).card :=
    fun j j' hj' v => hatom (bl.p j) j' (bl.prime j) (hBp _ (hblB j)).1 (hBp _ (hblB j)).2
      (mem_Icc.1 hj').1 ((pow_dvd_pow _ (mem_Icc.1 hj').2).trans ((hdvdM j).trans hBf)) v
  have h43 : n / 4 ≤ n / 3 := Nat.div_le_div_left (by norm_num) (by norm_num)
  have h42 : n / 4 ≤ n / 2 := Nat.div_le_div_left (by norm_num) (by norm_num)
  have hCp : ∀ j, ∀ c ∈ multC n β, Nat.Coprime c (bl.p j) := fun j c hc =>
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (bl.prime j)).2 fun h => by
      have h1 := (multC_facts hc).2 _ (bl.prime j) h
      have h2 := (hBp _ (hblB j)).2
      omega)
  have h2 : ∀ j, Real.exp (-(2 * β / 3) * Real.log (bl.p j)) ≤ 1 / 2 := fun j => by
    have hk := hpkey _ (hblB j)
    have hp0 : (0 : ℝ) < bl.p j := by exact_mod_cast (bl.prime j).pos
    have hlogp : 0 ≤ Real.log (bl.p j) := Real.log_nonneg (hp1 _ (hblB j))
    rw [Real.rpow_def_of_pos hp0] at hk
    have h2le : 2 ≤ Real.exp (2 * β / 3 * Real.log (bl.p j)) := by
      calc (2 : ℝ) ≤ 8 * (1 + Real.log n) := by linarith
        _ ≤ Real.exp (Real.log (bl.p j) * (β / 96)) := hk
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2le
  have hK : ∀ j, 8 * (1 + Real.log n) ≤ Real.sqrt (bl.p j) := fun j => by
    rw [Real.sqrt_eq_rpow]
    exact (hpkey _ (hblB j)).trans
      (Real.rpow_le_rpow_of_exponent_le (hp1 _ (hblB j)) (by linarith))
  have hsum := sum_err_lt bl.p bl.mono (fun j => (bl.prime j).one_lt.le)
    (fun j => hpn _ (hblB j)) hK
  have htc : ∀ i j, Nat.Coprime (t i) (bl.p j) := fun i j =>
    (Nat.coprime_primes (htp i).1 (bl.prime j)).2 fun h => by
      have h1 := (htp i).2.1
      have h2 := (hBp _ (hblB j)).2
      omega
  have hE : S'.image (fun s : ℕ => bl.coords (((s : ℤ) - a₀) / U)) =
      (S'.image (fun s : ℕ => ((s : ℤ) - a₀) / U)).image bl.coords := by
    rw [image_image]
    rfl
  rw [hE] at hshape
  obtain ⟨m0, hm0, hA0⟩ := half β hβ0.le bl _ hshape (multC n β) hC hρ hCp h2 hsum
    (fun i => t (Fin.castAdd 10 i)) (fun i j => htc _ j) (fun i => (htp _).1.pos)
  obtain ⟨m1, hm1, hA1⟩ := half β hβ0.le bl _ hshape (multC n β) hC hρ hCp h2 hsum
    (fun i => t (Fin.natAdd 10 i)) (fun i j => htc _ j) (fun i => (htp _).1.pos)
  obtain ⟨a, Sig, hSig, hcos⟩ := assemble hβ0 hβ1 hsize hCle hBT ht htp hS hU hS'S hdiv
    m0 m1 hm0 hm1 hA0 hA1
  exact ⟨U, bl.modulus, a, hU, hUM, by linarith, Sig, hSig, hcos⟩

end CosetSumsAux

open CosetSumsAux in
/-- **Lemma 9.** For large `n` and `L^{-1/3} ≤ β ≤ 1`, where `L = log n` and `T = bigT n`, let
`B ∣ n!` with `T/2 ≤ log B ≤ T` have all prime factors in `[n^β, n/4]`, and let `t` be `20`
distinct primes in `(n/2, n]`. There are `U > 0` and `M` with `U M ∣ B` and `log M ≥ T/8`, a
residue `a`, and a set `Σ` of integers `z ≤ e^{2T}` such that every `r ≡ a (mod U)` is
congruent modulo `U M` to an element of `Σ`. Each element of `Σ` is a sum of at most
`C₄ L log (2/β)` distinct divisors of `n#`, each divisible by some `t i` and with no other prime
factor above `n/2`. -/
theorem cosetsums : ∃ C₄ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ β : ℝ,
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
        ∀ r : ℕ, r ≡ a [MOD U] → ∃ z ∈ Sig, z ≡ r [MOD U * M] := by
  obtain ⟨C₃, N₁, hmany⟩ := many
  obtain ⟨N₂, hatom⟩ := atom
  obtain ⟨N₃, hpos⟩ := card_multC_pos
  obtain ⟨N₄, hCle⟩ := multC_le
  obtain ⟨N₅, hkey⟩ := eventually_key
  obtain ⟨N₆, hsize⟩ := eventually_size
  refine ⟨20 * max C₃ 0, max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) 2), ?_⟩
  intro n hn β hβ hβ1 B hBf hB1 hB2 hBp t ht htp
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨⟨hn1, hn2⟩, hn3, hn4⟩, ⟨hn5, hn6⟩, hn7⟩ := hn
  obtain ⟨S, hS, hScard⟩ := hmany n hn1 β hβ hβ1 B hB1 hB2
  exact main hn7 hβ hβ1 (hkey n hn5) (hsize n hn6) (hpos n hn3 β hβ hβ1)
    (hCle n hn4 β hβ hβ1) (hatom n hn2 β hβ hβ1) hBf hB1 hB2 hBp ht htp hS hScard

end ShortSums
