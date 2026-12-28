/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Local
public import Erdos18.PrimeSums

/-!
# Proposition 7: `h(n#) ≪ (log n)²`

Induction on `n`. At each stage represent `1 ≤ R ≤ A = x# ∏_{q ∈ Q₀} q`, where `Q₀` consists of
primes in `(x, n]` with `|Q₀| ≤ 4εx / log n`. If `R ≤ e^{ax/3}`, `local_sumDiv` with
`m = ⌊x/2⌋` finishes with `O(L log L)` terms. Otherwise (and `x > √n`), let `Q` be `Q₀` together
with all primes in `((1-ε)x, x]`, take `C = smoothSqfree n` (`card_smoothSqfree_ge`), apply
`exists_family_partial` with `η = 1/2` and primes `t ∈ (x/2, 3x/4]`, and `exists_sum_modEq`; reduce
modulo `M'` and continue with `x' = (1-ε)x` and the omitted primes as the new `Q₀`. After `O(L)`
stages of cost `O(L)` either we finish or reach `x ≤ √n`; then remove `Q₀` with the full modulus
(`O(L log L)` terms) and apply induction to `⌊x⌋#`, where `(log x)² ≤ L²/4`.

In the formalization the invariant on `Q₀` is `|Q₀| log x ≤ 5εx` with `ε = 1/(10⁶ K)`
(`PrimorialAux.Inv`), the stages are counted by `PrimorialAux.stages`, a single stage
is `PrimorialAux.partial_stage`, and the last one is `PrimorialAux.base_case`.
-/

@[expose] public section

open Finset Real

namespace ShortSums.PrimorialAux

/-! ### Constants and elementary estimates -/

/-- The stage ratio `ε = 1/(10⁶ K)`. -/
noncomputable def eps (K : ℕ) : ℝ := 1 / (1000000 * K)

theorem eps_pos {K : ℕ} (hK : 16 ≤ K) : 0 < eps K := by
  have : (16 : ℝ) ≤ K := by exact_mod_cast hK
  unfold eps
  positivity

theorem K_mul_eps {K : ℕ} (hK : 16 ≤ K) : (K : ℝ) * eps K = 1 / 1000000 := by
  have : (16 : ℝ) ≤ K := by exact_mod_cast hK
  unfold eps
  field_simp

theorem eps_le {K : ℕ} (hK : 16 ≤ K) : eps K ≤ 1 / 16000000 := by
  have : (16 : ℝ) ≤ K := by exact_mod_cast hK
  unfold eps
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The next stage: `x' = ⌊(1 - ε) x⌋`. -/
noncomputable def nx (K x : ℕ) : ℕ := ⌊(1 - eps K) * x⌋₊

/-- The number `A = x# ∏_{q ∈ Q₀} q` to be represented at a stage. -/
def stA (x : ℕ) (Q₀ : Finset ℕ) : ℕ := primorial x * ∏ q ∈ Q₀, q

/-- The invariant of a stage: `Q₀` consists of primes in `(x, n]` and `|Q₀| log x ≤ 5εx`. -/
def Inv (K n x : ℕ) (Q₀ : Finset ℕ) : Prop :=
  (∀ q ∈ Q₀, q.Prime ∧ x < q ∧ q ≤ n) ∧ (Q₀.card : ℝ) * Real.log x ≤ 5 * eps K * x

theorem stA_pos {K n x : ℕ} {Q₀ : Finset ℕ} (hI : Inv K n x Q₀) : 0 < stA x Q₀ :=
  Nat.mul_pos (primorial_pos x) (Finset.prod_pos fun q hq => (hI.1 q hq).1.pos)

theorem poly_le_exp {L : ℝ} (hL : 200 ≤ L) : 4 + 36 * L ^ 2 ≤ Real.exp L := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ L / 2)
  have h2 : Real.exp L = Real.exp (L / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2]
  have h3 : L ^ 2 / 8 ≤ Real.exp (L / 2) := by nlinarith
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : 40000 ≤ L ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg L)]

theorem le_cube {L : ℝ} (hL : 1 ≤ L) : L ≤ L ^ 3 := by
  have h : 1 ≤ L ^ 2 := one_le_pow₀ hL
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ L)]

theorem lin_le_sq {L : ℝ} (hL : 200 ≤ L) : 36.2 * L ≤ 2 + 18 * L ^ 2 := by nlinarith

theorem lin_le_exp {L : ℝ} (hL : 200 ≤ L) : 73 * L ≤ Real.exp L := by
  have := poly_le_exp hL
  nlinarith

/-- `∏_{q ∈ Q} q ≤ n^{|Q|} = e^{|Q| log n}`. -/
theorem prod_le_exp {n : ℕ} (hn : 0 < n) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q ≤ n) :
    ((∏ q ∈ Q, q : ℕ) : ℝ) ≤ Real.exp (Q.card * Real.log n) := by
  have h1 : ∏ q ∈ Q, q ≤ n ^ Q.card := Finset.prod_le_pow_card Q _ n hQ
  calc ((∏ q ∈ Q, q : ℕ) : ℝ) ≤ ((n ^ Q.card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = Real.exp (Q.card * Real.log n) := by
        rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn)]
        push_cast
        ring

/-- The bound `w x n P ≤ e^{x/30000}` used to compare `∑ Z` with `R`. -/
theorem exp_bound {n x : ℕ} {w P c : ℝ} (hL : 200 ≤ Real.log n)
    (hxL : 5000000 * Real.log n ≤ x) (hxn : (x : ℝ) ≤ n) (hw : w ≤ Real.exp (Real.log n))
    (hP0 : 0 ≤ P) (hP : P ≤ Real.exp (c * x)) (hc : c ≤ 1 / 500000) :
    w * x * n * P ≤ Real.exp (x / 30000) := by
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hL; linarith
  have hen : Real.exp (Real.log n) = n := Real.exp_log hn0
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  calc w * x * n * P ≤ Real.exp (Real.log n) * n * n * Real.exp (c * x) := by
        gcongr
    _ = Real.exp (3 * Real.log n + c * x) := by
        rw [show 3 * Real.log n + c * x = Real.log n + Real.log n + Real.log n + c * x by ring,
          Real.exp_add, Real.exp_add, Real.exp_add, hen]
    _ ≤ Real.exp (x / 30000) := by
        apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_right hc hx0]

/-- A smooth prime factor is at most `x / 4` once `x ≥ √n / 2` and `√n ≥ 2¹⁵`. -/
theorem smooth_le {n x p : ℕ} (hr : 32768 ≤ √(n : ℝ)) (hx : √(n : ℝ) / 2 ≤ x)
    (hp : (p : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ)) : p ≤ x / 4 := by
  by_contra h
  push Not at h
  have h1 : (x : ℝ) < 4 * p := by
    have : x < 4 * p := by omega
    exact_mod_cast this
  set r := √(n : ℝ) with hr_def
  have h2 : r / 8 < p := by linarith
  have h3 : (p : ℝ) ^ 5 ≤ (n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hp 5
    rw [← Real.rpow_mul_natCast (by positivity)] at this
    norm_num at this
    exact_mod_cast this
  have h4 : (n : ℝ) = r ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have h5 : (r / 8) ^ 5 < (p : ℝ) ^ 5 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  rw [h4] at h3
  have h6 : r ^ 4 * (r - 32768) ≥ 0 := mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- A residue class modulo `p` contains at most `n / p + 1` elements of `[1, n]`. -/
theorem card_filter_modEq_le (n p : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n)
    (v : ZMod p) : p * (S.filter (fun c : ℕ => (c : ZMod p) = v)).card ≤ n + p := by
  have h1 : (S.filter (fun c : ℕ => (c : ZMod p) = v)).card ≤ n / p + 1 := by
    have hinj : Set.InjOn (fun c => c / p) (S.filter (fun c : ℕ => (c : ZMod p) = v) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      have hmod : a % p = b % p := (ZMod.natCast_eq_natCast_iff' a b p).1 (ha.2.trans hb.2.symm)
      simp only at hab
      rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, hmod, hab]
    calc (S.filter (fun c : ℕ => (c : ZMod p) = v)).card
        = ((S.filter (fun c : ℕ => (c : ZMod p) = v)).image (fun c => c / p)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (n / p + 1)).card := by
          apply Finset.card_le_card
          intro m hm
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hm
          have := (Finset.mem_Icc.1 (hS (Finset.mem_filter.1 hc).1)).2
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right this))
      _ = n / p + 1 := Finset.card_range _
  calc p * (S.filter (fun c : ℕ => (c : ZMod p) = v)).card ≤ p * (n / p + 1) :=
        Nat.mul_le_mul_left _ h1
    _ = p * (n / p) + p := by ring
    _ ≤ n + p := by have := Nat.mul_div_le n p; omega

/-! ### The covering lemma in the form used here -/

/-- The hypotheses `CoverHyp` for the primes of a finite set `Q`, with `C = smoothSqfree n`. -/
theorem coverHyp_of_finset {x n K : ℕ} (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ x < 2 * q ∧ q ≤ n) (hsmall : 8 * K * Q.card ≤ (auxPrimes x).card)
    (hx : 160 ≤ x) (hxn : x ≤ n) (hK : 1 ≤ K) (hC : 2 * n ≤ K * (smoothSqfree n).card)
    (hsm : ∀ p : ℕ, (p : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) → p ≤ x / 4) :
    CoverHyp x n K (fun j => Q.orderEmbOfFin rfl j) (smoothSqfree n) where
  prime j := (hQ _ (Q.orderEmbOfFin_mem rfl j)).1
  lower j := (hQ _ (Q.orderEmbOfFin_mem rfl j)).2.1
  upper j := (hQ _ (Q.orderEmbOfFin_mem rfl j)).2.2
  inj := (Q.orderEmbOfFin rfl).injective
  small := hsmall
  large := hx
  le_n := hxn
  one_le_K := hK
  C_nonempty := by
    rw [← Finset.card_pos]
    by_contra h
    push Not at h
    have h0 : (smoothSqfree n).card = 0 := by omega
    rw [h0, mul_zero] at hC
    omega
  C_mem c hc := by
    simp only [smoothSqfree, Finset.mem_filter, Finset.mem_Icc] at hc
    exact ⟨hc.1.1, hc.2.1, hc.1.2, fun p hp => hsm p (hc.2.2 p hp)⟩
  C_cap j v := by
    have hqj := hQ _ (Q.orderEmbOfFin_mem rfl j)
    have h1 := card_filter_modEq_le n (Q.orderEmbOfFin rfl j) (smoothSqfree n)
      (Finset.filter_subset _ _) v
    have h2 := hqj.2.2
    linarith

/-- A summand with `TermOK` divides any `A` divisible by `x#`, by the primes of `T` and by the
`q j`. -/
theorem dvd_of_termOK {x k A u : ℕ} {q : Fin k → ℕ} {T : Finset ℕ} (h : TermOK x q T u)
    (hx : primorial x ∣ A) (hT : ∀ t ∈ T, t ∣ A) (hq : ∀ j, q j ∣ A) : u ∣ A := by
  obtain ⟨hsq, -, hp⟩ := h
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  apply Finset.prod_primes_dvd
  · intro p hpu
    exact (Nat.prime_of_mem_primeFactors hpu).prime
  · intro p hpu
    rcases hp p hpu with h1 | h1 | ⟨j, rfl⟩
    · exact dvd_trans ((Nat.prime_of_mem_primeFactors hpu).dvd_primorial_iff.2
        (h1.trans (Nat.div_le_self _ _))) hx
    · exact hT p h1
    · exact hq j

/-- Two families with disjoint sets of primes `t ∈ Tp` (eq. (5)), with all summands
dividing `A`. -/
theorem lift_divisors {x k s B M' A : ℕ} {q : Fin k → ℕ} {Tp : Finset ℕ}
    (hM' : 0 < M') (hTp : ∀ t ∈ Tp, DistPrime x q t) (hcard : 2 * s ≤ Tp.card)
    (hxA : primorial x ∣ A) (hTA : ∀ t ∈ Tp, t ∣ A) (hqA : ∀ j, q j ∣ A)
    (hfam : ∀ T : Finset ℕ, (∀ t ∈ T, DistPrime x q t) → s ≤ T.card →
      ∃ Sig : Finset ℕ, (∀ z ∈ Sig, ShortSum x q T s B z) ∧
        M' < 2 * (Sig.image (fun z : ℕ => (z : ZMod M'))).card) (y : ℕ) :
    ∃ Z : Finset ℕ, Z.card ≤ 2 * s ∧ (∀ z ∈ Z, z ∣ A ∧ ¬ M' ∣ z) ∧
      (∑ z ∈ Z, z) ≡ y [MOD M'] ∧ ∑ z ∈ Z, z ≤ 2 * s * B := by
  obtain ⟨T₁, hT₁, hT₁c⟩ := Finset.exists_subset_card_eq (show s ≤ Tp.card by omega)
  have hT₂c : s ≤ (Tp \ T₁).card := by
    have := Finset.card_sdiff_add_card_eq_card hT₁
    omega
  have hdisj : Disjoint T₁ (Tp \ T₁) := Finset.disjoint_sdiff
  have h₁ : ∀ t ∈ T₁, DistPrime x q t := fun t ht => hTp t (hT₁ ht)
  have h₂ : ∀ t ∈ Tp \ T₁, DistPrime x q t := fun t ht => hTp t (Finset.sdiff_subset ht)
  obtain ⟨Sig₁, hS₁, hc₁⟩ := hfam T₁ h₁ hT₁c.ge
  obtain ⟨Sig₂, hS₂, hc₂⟩ := hfam (Tp \ T₁) h₂ hT₂c
  obtain ⟨Z, hZc, hZ, hZmod, hZle⟩ := exists_sum_modEq hM' hdisj h₂ hS₁ hS₂ hc₁ hc₂ y
  refine ⟨Z, hZc, fun z hz => ⟨?_, (hZ z hz).2.2⟩, hZmod, hZle⟩
  rcases (hZ z hz).1 with h | h
  · exact dvd_of_termOK h hxA (fun t ht => hTA t (hT₁ ht)) hqA
  · exact dvd_of_termOK h hxA (fun t ht => hTA t (Finset.sdiff_subset ht)) hqA

/-! ### Standing constants -/

/-- The constants: `K` from `card_smoothSqfree_ge` and a threshold `X` for the prime counts. -/
structure Consts (K X n₀ : ℕ) : Prop where
  K16 : 16 ≤ K
  smooth : ∀ n ≥ n₀, 2 * n ≤ K * (smoothSqfree n).card
  aux : ∀ x ≥ X, (x : ℝ) / (16 * Real.log x) ≤ (auxPrimes x).card
  tpr : ∀ x ≥ X, (x : ℝ) / (16 * Real.log x) ≤ (primesIoc (x / 2) ⌊(3 / 4 : ℝ) * x⌋₊).card
  win : ∀ x ≥ X, ((primesIoc (nx K x) x).card : ℝ) ≤ 4 * eps K * x / Real.log x

theorem exists_consts : ∃ K X n₀ : ℕ, Consts K X n₀ := by
  obtain ⟨K, hK, n₀, hn₀⟩ := card_smoothSqfree_ge
  have hε := eps_pos hK
  have hε' := eps_le hK
  obtain ⟨X₁, h₁⟩ := eventually_card_primesIoc_ge (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨X₂, h₂⟩ := eventually_card_primesIoc_ge (1 / 2) (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨X₃, h₃⟩ := eventually_card_primesIoc_le (1 - eps K) 1 (by linarith) (by linarith)
  refine ⟨K, max X₁ (max X₂ X₃), n₀, hK, hn₀, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h := h₁ x (le_trans (le_max_left _ _) hx)
    rw [floor_quarter, floor_half] at h
    unfold auxPrimes
    convert h using 1
    ring
  · have h := h₂ x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx)
    rw [floor_half] at h
    convert h using 1
    ring
  · have h := h₃ x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
    rw [one_mul, Nat.floor_natCast] at h
    unfold nx
    convert h using 1
    ring

/-- `n` is large. -/
structure Big (X m₀ n₀ n : ℕ) : Prop where
  n₀le : n₀ ≤ n
  rX : 2 * ((X : ℝ) + 2 * m₀ + 400) ≤ √(n : ℝ)
  r32 : 32768 ≤ √(n : ℝ)
  L200 : 200 ≤ Real.log n
  L3 : 10000000 * Real.log n ^ 3 ≤ √(n : ℝ)

theorem exists_big (X m₀ n₀ : ℕ) : ∃ N : ℕ, ∀ n ≥ N, Big X m₀ n₀ n := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1
    (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 80000000 by norm_num)))
  set B : ℝ := max (max Y 1) (2 * ((X : ℝ) + 2 * m₀ + 400) + 32768) with hB
  refine ⟨max n₀ (max ⌈B ^ 2⌉₊ ⌈Real.exp 200⌉₊), fun n hn => ?_⟩
  have hn₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnB : B ^ 2 ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hne : Real.exp 200 ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hB1 : max Y 1 ≤ B := le_max_left _ _
  have hB2 : 2 * ((X : ℝ) + 2 * m₀ + 400) + 32768 ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := le_trans (le_trans zero_le_one (le_max_right _ _)) hB1
  have hrB : B ≤ √(n : ℝ) := (Real.le_sqrt hB0 (Nat.cast_nonneg _)).2 hnB
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hne
  have hL : 200 ≤ Real.log n := by rw [Real.le_log_iff_exp_le hn0]; exact hne
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  refine ⟨hn₀, by linarith, by linarith, hL, ?_⟩
  have hY' := hY (√(n : ℝ)) (le_trans (le_trans (le_max_left _ _) hB1) hrB)
  rw [Real.log_sqrt hn0.le, one_mul, add_zero] at hY'
  have hr0 : 0 < √(n : ℝ) := by linarith
  rw [div_lt_iff₀ hr0] at hY'
  have : (Real.log n / 2) ^ 3 = Real.log n ^ 3 / 8 := by ring
  linarith

theorem Big.facts {X m₀ n₀ n : ℕ} (hb : Big X m₀ n₀ n) {x : ℕ} (hx : √(n : ℝ) / 2 ≤ x)
    (hxn : x ≤ n) :
    X ≤ x ∧ 2 * m₀ + 400 ≤ x ∧ Real.log n / 3 ≤ Real.log x ∧ Real.log x ≤ Real.log n ∧
      5000000 * Real.log n ^ 3 ≤ x ∧ 2 + 18 * Real.log n ^ 2 ≤ x / (16 * Real.log x) := by
  have hrX := hb.rX
  have hr32 := hb.r32
  have hL := hb.L200
  have hL3 := hb.L3
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  have h1 : X ≤ x := by
    have : (X : ℝ) ≤ x := by linarith
    exact_mod_cast this
  have h2 : 2 * m₀ + 400 ≤ x := by
    have : ((2 * m₀ + 400 : ℕ) : ℝ) ≤ x := by push_cast; linarith
    exact_mod_cast this
  have hx0 : (0 : ℝ) < x := by linarith
  have hr0 : 0 < √(n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by
    have : (x : ℝ) ≤ n := by exact_mod_cast hxn
    linarith
  have hlx2 : Real.log x ≤ Real.log n := Real.log_le_log hx0 (by exact_mod_cast hxn)
  have hlx1 : Real.log n / 3 ≤ Real.log x := by
    have h3 : Real.log (√(n : ℝ) / 2) ≤ Real.log x := Real.log_le_log (by linarith) hx
    rw [Real.log_div hr0.ne' (by norm_num), Real.log_sqrt hn0.le] at h3
    have := Real.log_two_lt_d9
    linarith
  have hx3 : 5000000 * Real.log n ^ 3 ≤ x := by linarith
  refine ⟨h1, h2, hlx1, hlx2, hx3, ?_⟩
  have hlx0 : 0 < Real.log x := by linarith
  rw [le_div_iff₀ (by positivity)]
  have hL2 : 0 ≤ Real.log n ^ 2 := sq_nonneg _
  calc (2 + 18 * Real.log n ^ 2) * (16 * Real.log x)
      ≤ (2 + 18 * Real.log n ^ 2) * (16 * Real.log n) := by gcongr
    _ ≤ 5000000 * Real.log n ^ 3 := by nlinarith
    _ ≤ x := hx3

/-! ### One stage -/

/-- **A stage.** For `R > e^{x/30000}`, reduce modulo the retained primes `M'` of
`Q = Q₀ ∪ ((1-ε)x, x]` (`exists_family_partial` with `η = 1/2`) and continue at `x' = ⌊(1-ε)x⌋`
with the omitted primes. -/
theorem partial_stage {K X m₀ n₀ n : ℕ} (hc : Consts K X n₀) (hb : Big X m₀ n₀ n) {x : ℕ}
    (hx : √(n : ℝ) / 2 ≤ x) (hxn : x ≤ n) {Q₀ : Finset ℕ} (hI : Inv K n x Q₀) {R : ℕ}
    (hR : R ≤ stA x Q₀) (hRe : Real.exp (x / 30000) < R) (k' : ℕ)
    (ih : ∀ Q₁ : Finset ℕ, Inv K n (nx K x) Q₁ → ∀ R' ≤ stA (nx K x) Q₁,
      SumDiv (stA (nx K x) Q₁) R' k') :
    SumDiv (stA x Q₀) R (⌊37 * Real.log n⌋₊ + k') := by
  obtain ⟨hX, hx400, hlx1, hlx2, hx3, hxT⟩ := hb.facts hx hxn
  have hK := hc.K16
  have hε := eps_pos hK
  have hε' := eps_le hK
  have hKε := K_mul_eps hK
  have hL := hb.L200
  set ε := eps K with hεdef
  set L := Real.log n with hLdef
  have hxr : (400 : ℝ) ≤ x := by exact_mod_cast (le_trans (by omega) hx400)
  have hlx0 : 0 < Real.log x := by linarith
  have hn0 : 0 < n := by omega
  have hL3' : 5000000 * L ≤ x := by linarith [le_cube (by linarith : (1 : ℝ) ≤ L)]
  have hεx : ε * x ≤ x / 16000000 := by
    have := mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg x); linarith
  have hεx0 : 0 ≤ ε * x := mul_nonneg hε.le (Nat.cast_nonneg x)
  -- the next stage
  set x' := nx K x with hx'def
  have hx'le : (x' : ℝ) ≤ (1 - ε) * x := Nat.floor_le (by linarith)
  have hx'gt : (1 - ε) * x < x' + 1 := Nat.lt_floor_add_one _
  have hx'x : x' ≤ x := by
    have : (x' : ℝ) ≤ x := by linarith
    exact_mod_cast this
  -- the primes `Q`
  set W := primesIoc x' x with hW
  have hWc : (W.card : ℝ) * Real.log x ≤ 4 * ε * x := by
    have := hc.win x hX
    rwa [le_div_iff₀ hlx0] at this
  have hdisj : Disjoint W Q₀ := by
    rw [Finset.disjoint_left]
    intro p hpW hpQ
    have := (mem_primesIoc.1 hpW).2.1
    have := (hI.1 p hpQ).2.1
    omega
  set Q := W ∪ Q₀ with hQ
  have hQcard : (Q.card : ℝ) * Real.log x ≤ 9 * ε * x := by
    rw [Finset.card_union_of_disjoint hdisj]
    push_cast
    linarith [hI.2]
  have hQmem : ∀ q ∈ Q, q.Prime ∧ x' < q ∧ q ≤ n := by
    intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨h1, h2, h3⟩ := mem_primesIoc.1 h
      exact ⟨h3, h1, h2.trans hxn⟩
    · obtain ⟨h1, h2, h3⟩ := hI.1 q h
      exact ⟨h1, by omega, h3⟩
  have hQmem' : ∀ q ∈ Q, q.Prime ∧ x < 2 * q ∧ q ≤ n := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hQmem q hq
    refine ⟨h1, ?_, h3⟩
    have h4 : ((x' + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast h2
    push_cast at h4
    have : (x : ℝ) < 2 * q := by linarith
    exact_mod_cast this
  have hsmall : 8 * K * Q.card ≤ (auxPrimes x).card := by
    have h1 := hc.aux x hX
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : ((8 * K * Q.card : ℕ) : ℝ) * Real.log x ≤ (auxPrimes x).card * Real.log x := by
      push_cast
      have h3 : (8 * K * Q.card : ℝ) * Real.log x = 8 * K * (Q.card * Real.log x) := by ring
      have h4 : (0 : ℝ) ≤ 8 * K := by positivity
      rw [h3]
      have h5 := mul_le_mul_of_nonneg_left hQcard h4
      have h6 : 8 * (K : ℝ) * (9 * ε * x) = 72 * x / 1000000 := by
        rw [show 8 * (K : ℝ) * (9 * ε * x) = 72 * (K * ε) * x by ring, hKε]; ring
      linarith
    exact_mod_cast le_of_mul_le_mul_right h2 hlx0
  have hq := coverHyp_of_finset Q hQmem' hsmall (by omega) hxn (by omega)
    (hc.smooth n hb.n₀le) (fun p hp => smooth_le hb.r32 hx hp)
  obtain ⟨s, hs, Rs, hRs, hfam⟩ := exists_family_partial hq (1 / 2) (by norm_num) (by norm_num)
  have hlog4 : Real.log (2 / (1 / 2)) < 1.3863 := by
    rw [show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hs' : (s : ℝ) ≤ 18.1 * L := by
    have := mul_le_mul_of_nonneg_left hlog4.le (by linarith : (0 : ℝ) ≤ 13 * L)
    linarith
  set qf : Fin Q.card → ℕ := fun j => Q.orderEmbOfFin rfl j with hqf
  have hqfQ : ∀ j, qf j ∈ Q := fun j => Q.orderEmbOfFin_mem rfl j
  have hqf_inj : Function.Injective qf := (Q.orderEmbOfFin rfl).injective
  have hprodQ : ∏ j, qf j = ∏ p ∈ Q, p := by
    conv_rhs => rw [← Q.image_orderEmbOfFin_univ rfl]
    rw [Finset.prod_image (fun a _ b _ h => hqf_inj h)]
  set M' := ∏ j ∈ Rs, qf j with hM'
  have hM'0 : 0 < M' := Finset.prod_pos fun j _ => (hQmem _ (hqfQ j)).1.pos
  set Tp := primesIoc (x / 2) ⌊(3 / 4 : ℝ) * x⌋₊ with hTp
  have h34 : ⌊(3 / 4 : ℝ) * x⌋₊ ≤ x' := Nat.floor_le_floor (by linarith)
  have hTpmem : ∀ t ∈ Tp, DistPrime x qf t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := mem_primesIoc.1 ht
    refine ⟨h3, by omega, by omega, fun j hj => ?_⟩
    have := (hQmem _ (hqfQ j)).2.1
    omega
  have hTpc : 2 * s ≤ Tp.card := by
    have h1 := hc.tpr x hX
    have h2 : ((2 * s : ℕ) : ℝ) ≤ Tp.card := by
      push_cast
      have := lin_le_sq hL
      linarith
    exact_mod_cast h2
  have hxA : primorial x ∣ stA x Q₀ := dvd_mul_right _ _
  have hTA : ∀ t ∈ Tp, t ∣ stA x Q₀ := fun t ht =>
    dvd_trans ((mem_primesIoc.1 ht).2.2.dvd_primorial_iff.2
      (le_trans (mem_primesIoc.1 ht).2.1 (le_trans h34 hx'x))) hxA
  have hqA : ∀ j, qf j ∣ stA x Q₀ := by
    intro j
    rcases Finset.mem_union.1 (hqfQ j) with h | h
    · exact dvd_trans ((mem_primesIoc.1 h).2.2.dvd_primorial_iff.2 (mem_primesIoc.1 h).2.1) hxA
    · exact dvd_trans (Finset.dvd_prod_of_mem (fun p : ℕ => p) h)
        (by unfold stA; exact dvd_mul_left _ _)
  obtain ⟨Z, hZc, hZd, hZmod, hZle⟩ := lift_divisors hM'0 hTpmem hTpc hxA hTA hqA hfam R
  -- `∑ Z ≤ R`
  have hPQ : ((∏ p ∈ Q, p : ℕ) : ℝ) ≤ Real.exp (27 * ε * x) := by
    refine (prod_le_exp hn0 Q fun q hq => (hQmem q hq).2.2).trans (Real.exp_le_exp.2 ?_)
    have : (Q.card : ℝ) * L ≤ (Q.card : ℝ) * (3 * Real.log x) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have hZR : ∑ z ∈ Z, z ≤ R := by
    have h1 : ((2 * s * (2 * x * n * ∏ j, qf j) : ℕ) : ℝ) =
        4 * s * x * n * ((∏ p ∈ Q, p : ℕ) : ℝ) := by
      rw [hprodQ]; push_cast; ring
    have h2 : 4 * (s : ℝ) ≤ Real.exp L := by
      have := lin_le_exp hL
      linarith
    have h3 := exp_bound (w := 4 * s) (P := ((∏ p ∈ Q, p : ℕ) : ℝ)) (c := 27 * ε) hL hL3'
      (by exact_mod_cast hxn) h2 (by positivity) hPQ (by linarith)
    have h4 : ((∑ z ∈ Z, z : ℕ) : ℝ) < R := by
      calc ((∑ z ∈ Z, z : ℕ) : ℝ) ≤ ((2 * s * (2 * x * n * ∏ j, qf j) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hZle
        _ ≤ Real.exp (x / 30000) := by rw [h1]; exact h3
        _ < R := hRe
    exact Nat.cast_le.mp h4.le
  -- the new stage
  set Q₁ := (Rsᶜ).image qf with hQ₁
  have hprodQ₁ : ∏ p ∈ Q₁, p = ∏ j ∈ Rsᶜ, qf j :=
    Finset.prod_image (fun a _ b _ h => hqf_inj h)
  have hcardQ₁ : Q₁.card = (Rsᶜ).card := Finset.card_image_of_injective _ hqf_inj
  have hfac : stA x Q₀ = M' * stA x' Q₁ := by
    unfold stA
    rw [primorial_eq_mul_prod_primesIoc hx'x, hprodQ₁]
    have h1 : (∏ p ∈ W, p) * ∏ p ∈ Q₀, p = ∏ p ∈ Q, p := (Finset.prod_union hdisj).symm
    have h2 : (∏ j ∈ Rs, qf j) * ∏ j ∈ Rsᶜ, qf j = ∏ j, qf j := Finset.prod_mul_prod_compl Rs _
    calc primorial x' * (∏ p ∈ W, p) * ∏ p ∈ Q₀, p = primorial x' * ∏ j, qf j := by
          rw [mul_assoc, h1, hprodQ]
      _ = M' * (primorial x' * ∏ j ∈ Rsᶜ, qf j) := by rw [← h2]; ring
  have hM'A : M' ∣ stA x Q₀ := ⟨stA x' Q₁, hfac⟩
  have hdiv : stA x Q₀ / M' = stA x' Q₁ := by
    rw [hfac]; exact Nat.mul_div_cancel_left _ hM'0
  have hI₁ : Inv K n x' Q₁ := by
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact hQmem _ (hqfQ j)
    · have hx'pos : (0 : ℝ) < x' := by linarith
      have hlx' : Real.log x' ≤ Real.log x := Real.log_le_log hx'pos (by exact_mod_cast hx'x)
      have hc1 : (Q₁.card : ℝ) ≤ 1 / 2 * Q.card := by rw [hcardQ₁]; exact hRs
      have h1 : (Q₁.card : ℝ) * Real.log x' ≤ (Q₁.card : ℝ) * Real.log x :=
        mul_le_mul_of_nonneg_left hlx' (Nat.cast_nonneg _)
      have h2 : (Q₁.card : ℝ) * Real.log x ≤ 1 / 2 * Q.card * Real.log x :=
        mul_le_mul_of_nonneg_right hc1 hlx0.le
      have h3 : (0.9 : ℝ) * x ≤ x' := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 5 * ε)
      linarith
  have hrest : SumDiv (stA x Q₀ / M') ((R - ∑ z ∈ Z, z) / M') k' := by
    rw [hdiv]
    refine ih Q₁ hI₁ _ ?_
    rw [← hdiv]
    exact Nat.div_le_div_right (le_trans (Nat.sub_le _ _) hR)
  have hred := SumDiv.reduce (stA_pos hI).ne' hM'A Z hZd hZmod hZR hrest
  refine hred.mono (Nat.add_le_add_right ?_ _)
  refine le_trans hZc (Nat.le_floor ?_)
  push_cast
  linarith

/-- **The last stage.** For `R > e^{x/30000}` and `Q₀ ≠ ∅`, reduce modulo `∏ Q₀`
(`exists_family_full`), leaving a representation by divisors of `x#`. -/
theorem full_stage {K X m₀ n₀ n : ℕ} (hc : Consts K X n₀) (hb : Big X m₀ n₀ n) {x : ℕ}
    (hx : √(n : ℝ) / 2 ≤ x) (hxn : x ≤ n) {Q₀ : Finset ℕ} (hI : Inv K n x Q₀)
    (hne : Q₀.Nonempty) {R : ℕ} (hR : R ≤ stA x Q₀) (hRe : Real.exp (x / 30000) < R) (k' : ℕ)
    (ih : ∀ R' ≤ primorial x, SumDiv (primorial x) R' k') :
    SumDiv (stA x Q₀) R (⌊2 + 18 * Real.log n * Real.log (Real.log n)⌋₊ + k') := by
  obtain ⟨hX, hx400, hlx1, hlx2, hx3, hxT⟩ := hb.facts hx hxn
  have hK := hc.K16
  have hε := eps_pos hK
  have hε' := eps_le hK
  have hKε := K_mul_eps hK
  have hL := hb.L200
  set ε := eps K with hεdef
  set L := Real.log n with hLdef
  have hxr : (400 : ℝ) ≤ x := by exact_mod_cast (le_trans (by omega) hx400)
  have hlx0 : 0 < Real.log x := by linarith
  have hn0 : 0 < n := by omega
  have hL3' : 5000000 * L ≤ x := by linarith [le_cube (by linarith : (1 : ℝ) ≤ L)]
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLlogL : L * Real.log L ≤ L ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hlogL (by linarith)
  have hQmem' : ∀ q ∈ Q₀, q.Prime ∧ x < 2 * q ∧ q ≤ n := fun q hq =>
    ⟨(hI.1 q hq).1, by have := (hI.1 q hq).2.1; omega, (hI.1 q hq).2.2⟩
  have hsmall : 8 * K * Q₀.card ≤ (auxPrimes x).card := by
    have h1 := hc.aux x hX
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : ((8 * K * Q₀.card : ℕ) : ℝ) * Real.log x ≤ (auxPrimes x).card * Real.log x := by
      push_cast
      have h3 : (8 * K * Q₀.card : ℝ) * Real.log x = 8 * K * (Q₀.card * Real.log x) := by ring
      have h4 : (0 : ℝ) ≤ 8 * K := by positivity
      rw [h3]
      have h5 := mul_le_mul_of_nonneg_left hI.2 h4
      have h6 : 8 * (K : ℝ) * (5 * ε * x) = 40 * x / 1000000 := by
        rw [show 8 * (K : ℝ) * (5 * ε * x) = 40 * (K * ε) * x by ring, hKε]; ring
      linarith
    exact_mod_cast le_of_mul_le_mul_right h2 hlx0
  have hq := coverHyp_of_finset Q₀ hQmem' hsmall (by omega) hxn (by omega)
    (hc.smooth n hb.n₀le) (fun p hp => smooth_le hb.r32 hx hp)
  have hk : 1 ≤ Q₀.card := Finset.card_pos.2 hne
  obtain ⟨s, hs, hfam⟩ := exists_family_full hq hk (by omega)
  have hJx : (auxPrimes x).card ≤ n := by
    unfold auxPrimes primesIoc
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ioc]
    omega
  have hJL : Real.log (auxPrimes x).card ≤ L := by
    have hJ0 : 0 < (auxPrimes x).card := by
      have : 8 * K * Q₀.card ≥ 8 := by
        have := Nat.mul_le_mul (show 8 * 1 ≤ 8 * K by omega) hk
        omega
      omega
    exact Real.log_le_log (by exact_mod_cast hJ0) (by exact_mod_cast hJx)
  have hratio := LocalAux.log_ratio_le hsmall (by omega) hk hJL
  have hs' : (s : ℝ) ≤ 1 + 9 * L * Real.log L := by
    have := mul_le_mul_of_nonneg_left hratio (by linarith : (0 : ℝ) ≤ 9 * L)
    linarith
  set qf : Fin Q₀.card → ℕ := fun j => Q₀.orderEmbOfFin rfl j with hqf
  have hqfQ : ∀ j, qf j ∈ Q₀ := fun j => Q₀.orderEmbOfFin_mem rfl j
  have hqf_inj : Function.Injective qf := (Q₀.orderEmbOfFin rfl).injective
  have hprodQ : ∏ j, qf j = ∏ p ∈ Q₀, p := by
    conv_rhs => rw [← Q₀.image_orderEmbOfFin_univ rfl]
    rw [Finset.prod_image (fun a _ b _ h => hqf_inj h)]
  set M' := ∏ j, qf j with hM'
  have hM'0 : 0 < M' := Finset.prod_pos fun j _ => (hI.1 _ (hqfQ j)).1.pos
  set Tp := primesIoc (x / 2) ⌊(3 / 4 : ℝ) * x⌋₊ with hTp
  have h34 : ⌊(3 / 4 : ℝ) * x⌋₊ ≤ x := Nat.floor_le_of_le (by linarith)
  have hTpmem : ∀ t ∈ Tp, DistPrime x qf t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := mem_primesIoc.1 ht
    refine ⟨h3, by omega, by omega, fun j hj => ?_⟩
    have := (hI.1 _ (hqfQ j)).2.1
    omega
  have hTpc : 2 * s ≤ Tp.card := by
    have h1 := hc.tpr x hX
    have h2 : ((2 * s : ℕ) : ℝ) ≤ Tp.card := by
      push_cast
      linarith
    exact_mod_cast h2
  have hxA : primorial x ∣ stA x Q₀ := dvd_mul_right _ _
  have hTA : ∀ t ∈ Tp, t ∣ stA x Q₀ := fun t ht =>
    dvd_trans ((mem_primesIoc.1 ht).2.2.dvd_primorial_iff.2
      (le_trans (mem_primesIoc.1 ht).2.1 h34)) hxA
  have hqA : ∀ j, qf j ∣ stA x Q₀ := fun j =>
    dvd_trans (Finset.dvd_prod_of_mem (fun p : ℕ => p) (hqfQ j))
      (by unfold stA; exact dvd_mul_left _ _)
  obtain ⟨Z, hZc, hZd, hZmod, hZle⟩ := lift_divisors hM'0 hTpmem hTpc hxA hTA hqA hfam R
  -- `∑ Z ≤ R`
  have hPQ : ((∏ p ∈ Q₀, p : ℕ) : ℝ) ≤ Real.exp (15 * ε * x) := by
    refine (prod_le_exp hn0 Q₀ fun q hq => (hI.1 q hq).2.2).trans (Real.exp_le_exp.2 ?_)
    have : (Q₀.card : ℝ) * L ≤ (Q₀.card : ℝ) * (3 * Real.log x) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith [hI.2]
  have hZR : ∑ z ∈ Z, z ≤ R := by
    have h1 : ((2 * s * (2 * x * n * M') : ℕ) : ℝ) =
        4 * s * x * n * ((∏ p ∈ Q₀, p : ℕ) : ℝ) := by
      rw [hprodQ]; push_cast; ring
    have h2 : 4 * (s : ℝ) ≤ Real.exp L := by
      have := poly_le_exp hL
      linarith
    have h3 := exp_bound (w := 4 * s) (P := ((∏ p ∈ Q₀, p : ℕ) : ℝ)) (c := 15 * ε) hL hL3'
      (by exact_mod_cast hxn) h2 (by positivity) hPQ (by linarith)
    have h4 : ((∑ z ∈ Z, z : ℕ) : ℝ) < R := by
      calc ((∑ z ∈ Z, z : ℕ) : ℝ) ≤ ((2 * s * (2 * x * n * M') : ℕ) : ℝ) :=
            Nat.cast_le.mpr hZle
        _ ≤ Real.exp (x / 30000) := by rw [h1]; exact h3
        _ < R := hRe
    exact Nat.cast_le.mp h4.le
  -- reduce to `x#`
  have hfac : stA x Q₀ = M' * primorial x := by
    unfold stA
    rw [hprodQ, mul_comm]
  have hM'A : M' ∣ stA x Q₀ := ⟨primorial x, hfac⟩
  have hdiv : stA x Q₀ / M' = primorial x := by
    rw [hfac]; exact Nat.mul_div_cancel_left _ hM'0
  have hrest : SumDiv (stA x Q₀ / M') ((R - ∑ z ∈ Z, z) / M') k' := by
    rw [hdiv]
    refine ih _ ?_
    rw [← hdiv]
    exact Nat.div_le_div_right (le_trans (Nat.sub_le _ _) hR)
  have hred := SumDiv.reduce (stA_pos hI).ne' hM'A Z hZd hZmod hZR hrest
  refine hred.mono (Nat.add_le_add_right ?_ _)
  refine le_trans hZc (Nat.le_floor ?_)
  push_cast
  linarith

/-- **Small `R`**: `local_sumDiv` with `m = ⌊x/2⌋`. -/
theorem local_case {Cl : ℝ} {m₀ : ℕ}
    (hloc : ∀ m ≥ m₀, ∀ y : ℕ, (y : ℝ) ≤ Real.exp (m / 10000) →
      SumDiv (primorial (2 * m)) y ⌊Cl * Real.log m * Real.log (Real.log m)⌋₊)
    {n x : ℕ} (hx : 2 * m₀ + 6 ≤ x) (hxn : x ≤ n) {N : ℕ} (hxN : primorial x ∣ N) (hN : N ≠ 0)
    {R : ℕ} (hRe : (R : ℝ) ≤ Real.exp (x / 30000)) :
    SumDiv N R ⌊max Cl 0 * Real.log n * Real.log (Real.log n)⌋₊ := by
  set m := x / 2 with hm
  have hm₀ : m₀ ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have h3m : x ≤ 3 * m := by omega
  have hRm : (R : ℝ) ≤ Real.exp (m / 10000) := by
    refine hRe.trans (Real.exp_le_exp.2 ?_)
    have : (x : ℝ) ≤ 3 * m := by exact_mod_cast h3m
    linarith
  have h1 := hloc m hm₀ R hRm
  have h2 : primorial (2 * m) ∣ N := dvd_trans (primorial_dvd_primorial (by omega)) hxN
  refine (h1.of_dvd h2 hN).mono (Nat.floor_le_floor ?_)
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hlm : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hln : Real.log m ≤ Real.log n := Real.log_le_log (by positivity) hmn
  have hll0 : 0 ≤ Real.log (Real.log m) := Real.log_nonneg hlm
  have hll : Real.log (Real.log m) ≤ Real.log (Real.log n) := Real.log_le_log (by linarith) hln
  have hC : Cl ≤ max Cl 0 := le_max_left _ _
  have hC0 : 0 ≤ max Cl 0 := le_max_right _ _
  have hp0 : 0 ≤ Real.log m * Real.log (Real.log m) := mul_nonneg (by linarith) hll0
  calc Cl * Real.log m * Real.log (Real.log m)
      = Cl * (Real.log m * Real.log (Real.log m)) := by ring
    _ ≤ max Cl 0 * (Real.log m * Real.log (Real.log m)) := mul_le_mul_of_nonneg_right hC hp0
    _ ≤ max Cl 0 * (Real.log n * Real.log (Real.log n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hln hll hll0 (by linarith)) hC0
    _ = max Cl 0 * Real.log n * Real.log (Real.log n) := by ring

/-- **The base of the stage induction**: local, empty `Q₀`, or `full_stage`. -/
theorem base_case {K X m₀ n₀ n : ℕ} (hc : Consts K X n₀) (hb : Big X m₀ n₀ n) {Cl : ℝ}
    (hloc : ∀ m ≥ m₀, ∀ y : ℕ, (y : ℝ) ≤ Real.exp (m / 10000) →
      SumDiv (primorial (2 * m)) y ⌊Cl * Real.log m * Real.log (Real.log m)⌋₊)
    {x : ℕ} (hx : √(n : ℝ) / 2 ≤ x) (hxn : x ≤ n) {Q₀ : Finset ℕ} (hI : Inv K n x Q₀) (F : ℕ)
    (hF : ∀ R' ≤ primorial x, SumDiv (primorial x) R' F) {R : ℕ} (hR : R ≤ stA x Q₀) :
    SumDiv (stA x Q₀) R (⌊max Cl 0 * Real.log n * Real.log (Real.log n)⌋₊ +
      ⌊2 + 18 * Real.log n * Real.log (Real.log n)⌋₊ + F) := by
  obtain ⟨-, hx400, -⟩ := hb.facts hx hxn
  by_cases hRe : (R : ℝ) ≤ Real.exp (x / 30000)
  · exact (local_case hloc (by omega) hxn (dvd_mul_right _ _) (stA_pos hI).ne' hRe).mono
      (by omega)
  push Not at hRe
  rcases Finset.eq_empty_or_nonempty Q₀ with hQ | hQ
  · subst hQ
    have h : stA x ∅ = primorial x := by simp [stA]
    rw [h] at hR ⊢
    exact (hF R hR).mono (by omega)
  · exact (full_stage hc hb hx hxn hI hQ hR hRe F hF).mono (by omega)

/-! ### Counting the stages -/

/-- **The stage induction.** If `x (1-ε)^i ≤ r`, then at most `i` partial stages occur before
the base case. -/
theorem stages {K n : ℕ} {r : ℝ} (hK : 16 ≤ K) (hr : 4 ≤ r) {S₁ B₀ : ℕ}
    (hbase : ∀ x : ℕ, r / 2 ≤ x → (x : ℝ) ≤ r → ∀ Q₀, Inv K n x Q₀ →
      ∀ R ≤ stA x Q₀, SumDiv (stA x Q₀) R B₀)
    (hloc : ∀ x : ℕ, r / 2 ≤ x → x ≤ n → ∀ Q₀, Inv K n x Q₀ →
      ∀ R ≤ stA x Q₀, (R : ℝ) ≤ Real.exp (x / 30000) → SumDiv (stA x Q₀) R B₀)
    (hstep : ∀ x : ℕ, r / 2 ≤ x → x ≤ n → ∀ Q₀, Inv K n x Q₀ →
      ∀ R ≤ stA x Q₀, Real.exp (x / 30000) < R → ∀ k' : ℕ,
        (∀ Q₁, Inv K n (nx K x) Q₁ → ∀ R' ≤ stA (nx K x) Q₁, SumDiv (stA (nx K x) Q₁) R' k') →
        SumDiv (stA x Q₀) R (S₁ + k')) :
    ∀ i x : ℕ, r / 2 ≤ x → x ≤ n → (x : ℝ) * (1 - eps K) ^ i ≤ r → ∀ Q₀, Inv K n x Q₀ →
      ∀ R ≤ stA x Q₀, SumDiv (stA x Q₀) R (i * S₁ + B₀) := by
  have hε := eps_pos hK
  have hε' := eps_le hK
  intro i
  induction i with
  | zero =>
    intro x hx _ hxr Q₀ hI R hR
    rw [pow_zero, mul_one] at hxr
    simpa using hbase x hx hxr Q₀ hI R hR
  | succ i ih =>
    intro x hx hxn hxr Q₀ hI R hR
    by_cases hxr' : (x : ℝ) ≤ r
    · exact (hbase x hx hxr' Q₀ hI R hR).mono (by omega)
    push Not at hxr'
    by_cases hRe : (R : ℝ) ≤ Real.exp (x / 30000)
    · exact (hloc x hx hxn Q₀ hI R hR hRe).mono (by omega)
    push Not at hRe
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hx'le : (nx K x : ℝ) ≤ (1 - eps K) * x := Nat.floor_le (by nlinarith)
    have hx'gt : (1 - eps K) * x < nx K x + 1 := Nat.lt_floor_add_one _
    have hεx : eps K * x ≤ x / 16000000 := by
      have := mul_le_mul_of_nonneg_right hε' hx0; linarith
    have h1 : r / 2 ≤ nx K x := by linarith
    have h2 : nx K x ≤ n := by
      have : (nx K x : ℝ) ≤ n := by
        have : (x : ℝ) ≤ n := by exact_mod_cast hxn
        nlinarith
      exact_mod_cast this
    have h3 : (nx K x : ℝ) * (1 - eps K) ^ i ≤ r := by
      have hp : 0 ≤ (1 - eps K) ^ i := pow_nonneg (by linarith) i
      calc (nx K x : ℝ) * (1 - eps K) ^ i ≤ (1 - eps K) * x * (1 - eps K) ^ i :=
            mul_le_mul_of_nonneg_right hx'le hp
        _ = x * (1 - eps K) ^ (i + 1) := by ring
        _ ≤ r := hxr
    have := hstep x hx hxn Q₀ hI R hR hRe (i * S₁ + B₀)
      (fun Q₁ hI₁ R' hR' => ih (nx K x) h1 h2 h3 Q₁ hI₁ R' hR')
    exact this.mono (le_of_eq (by ring))

/-- The final count: `⌈L/(2ε)⌉ ⌊37L⌋ + B₀ ≤ ⌊C (log (n+2))²⌋`. -/
theorem final_count {K : ℕ} (hK : 16 ≤ K) {Cl' C L ℓ ρ : ℝ} (hCl : 0 ≤ Cl')
    (hC : 37000000 * K + 2 * Cl' + 40 ≤ C) (hL : 200 ≤ L) (hℓ : L ≤ ℓ) (hρ : ρ ≤ L / 2 + 1)
    (hρ0 : 0 ≤ ρ) :
    ⌈L / (2 * eps K)⌉₊ * ⌊37 * L⌋₊ + (⌊Cl' * L * Real.log L⌋₊ + ⌊2 + 18 * L * Real.log L⌋₊ +
      ⌊C * ρ ^ 2⌋₊) ≤ ⌊C * ℓ ^ 2⌋₊ := by
  have hε := eps_pos hK
  have hKε := K_mul_eps hK
  have hK0 : (16 : ℝ) ≤ K := by exact_mod_cast hK
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hC0 : 0 ≤ C := by linarith
  apply Nat.le_floor
  push_cast
  have h1' : L / (2 * eps K) = 500000 * K * L := by
    rw [div_eq_iff (by positivity)]
    have : (500000 : ℝ) * K * L * (2 * eps K) = 1000000 * (K * eps K) * L := by ring
    rw [this, hKε]; ring
  have h1 : (⌈L / (2 * eps K)⌉₊ : ℝ) ≤ 500000 * K * L + 1 := by
    rw [← h1']; exact (Nat.ceil_lt_add_one (by positivity)).le
  have h2 : (⌊37 * L⌋₊ : ℝ) ≤ 37 * L := Nat.floor_le (by positivity)
  have h3 : (⌊Cl' * L * Real.log L⌋₊ : ℝ) ≤ Cl' * L * Real.log L := Nat.floor_le (by positivity)
  have h4 : (⌊2 + 18 * L * Real.log L⌋₊ : ℝ) ≤ 2 + 18 * L * Real.log L :=
    Nat.floor_le (by positivity)
  have h5 : (⌊C * ρ ^ 2⌋₊ : ℝ) ≤ C * ρ ^ 2 := Nat.floor_le (by positivity)
  have hA : (⌈L / (2 * eps K)⌉₊ : ℝ) * ⌊37 * L⌋₊ ≤ (500000 * K * L + 1) * (37 * L) :=
    mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have hLL : L * Real.log L ≤ L ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hlogL (by linarith)
  have hB : Cl' * L * Real.log L ≤ Cl' * L ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLL hCl
  have hD : C * ρ ^ 2 ≤ C * (L / 2 + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ 2) hC0
  have hE : C * L ^ 2 ≤ C * ℓ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hℓ 2) hC0
  have h6 : (37000000 * K + 2 * Cl' + 40) * L ^ 2 ≤ C * L ^ 2 :=
    mul_le_mul_of_nonneg_right hC (sq_nonneg L)
  have h7 : 0 ≤ C * (L ^ 2 / 4 - L - 1) := mul_nonneg hC0 (by nlinarith)
  have h8 : 37 * L + 2 ≤ 2 * L ^ 2 := by nlinarith
  nlinarith

end ShortSums.PrimorialAux

namespace ShortSums

open PrimorialAux in
/-- **Proposition 7, first assertion**: `h(n#) ≪ (log n)²`. For every `n`, every `0 ≤ R ≤ n#` is a
sum of at most `C log(n + 2)²` distinct divisors of `n#`. -/
theorem primorial_sumDiv : ∃ C : ℝ, ∀ n R : ℕ, R ≤ primorial n →
    SumDiv (primorial n) R ⌊C * Real.log (n + 2) ^ 2⌋₊ := by
  obtain ⟨K, X, n₀, hc⟩ := exists_consts
  obtain ⟨Cl, m₀, hloc⟩ := local_sumDiv
  obtain ⟨N, hN⟩ := exists_big X m₀ n₀
  have hK := hc.K16
  have hCl0 : 0 ≤ max Cl 0 := le_max_right _ _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  set C : ℝ := 37000000 * K + 2 * max Cl 0 + 40 + 5 * N with hC
  have hC1 : 37000000 * K + 2 * max Cl 0 + 40 ≤ C := by linarith
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hR
  have hlog2 := Real.log_two_gt_d9
  have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hnN : n < N
  · -- small `n`: the greedy algorithm
    refine (sumDiv_greedy hR).mono (Nat.le_floor ?_)
    have h1 : Nat.log 2 R < 2 * n + 1 := by
      rcases Nat.eq_zero_or_pos R with rfl | hR0
      · simp
      apply Nat.log_lt_of_lt_pow hR0.ne'
      calc R ≤ 4 ^ n := hR.trans (primorial_le_four_pow n)
        _ = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
        _ < 2 ^ (2 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : ((Nat.log 2 R + 1 : ℕ) : ℝ) ≤ 2 * n + 1 := by exact_mod_cast h1
    have hℓ : (0.69 : ℝ) ≤ Real.log (n + 2) := by
      have : Real.log 2 ≤ Real.log (n + 2) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hn : (n : ℝ) + 1 ≤ N := by exact_mod_cast hnN
    have hsq : (0.47 : ℝ) ≤ Real.log (n + 2) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hsq hC0
    linarith
  push Not at hnN
  have hb := hN n hnN
  have hL200 := hb.L200
  have hr32 := hb.r32
  set r := √(n : ℝ) with hr
  set L := Real.log n with hL
  have hn0 : (0 : ℝ) < n := by
    rcases hn0'.lt_or_eq with h | h
    · exact h
    · rw [hL, ← h, Real.log_zero] at hL200; linarith
  have hrn : (n : ℝ) = r ^ 2 := (Real.sq_sqrt hn0.le).symm
  have hrlt : r < n := by nlinarith
  have hlogr : Real.log r = L / 2 := Real.log_sqrt hn0.le
  -- the induction hypothesis below `√n`
  have hF : ∀ x : ℕ, (x : ℝ) ≤ r → ∀ R' ≤ primorial x,
      SumDiv (primorial x) R' ⌊C * Real.log (r + 2) ^ 2⌋₊ := by
    intro x hxr R' hR'
    have hxn : x < n := by
      have : (x : ℝ) < n := by linarith
      exact_mod_cast this
    refine (ih x hxn R' hR').mono (Nat.floor_le_floor ?_)
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have h1 : Real.log (x + 2) ≤ Real.log (r + 2) := Real.log_le_log (by linarith) (by linarith)
    have h0 : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) hC0
  have key := stages (n := n) (S₁ := ⌊37 * L⌋₊)
    (B₀ := ⌊max Cl 0 * L * Real.log L⌋₊ + ⌊2 + 18 * L * Real.log L⌋₊ +
      ⌊C * Real.log (r + 2) ^ 2⌋₊) hK (by linarith)
    (fun x hx hxr Q₀ hI R hR => base_case hc hb hloc hx
      (by have : (x : ℝ) ≤ n := by linarith
          exact_mod_cast this) hI _ (hF x hxr) hR)
    (fun x hx hxn Q₀ hI R hR hRe => (local_case hloc
      (by have := (hb.facts hx hxn).2.1; omega) hxn (dvd_mul_right _ _)
      (stA_pos hI).ne' hRe).mono (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (fun x hx hxn Q₀ hI R hR hRe k' ih' => partial_stage hc hb hx hxn hI hR hRe k' ih')
  -- `n (1-ε)^i ≤ √n` for `i = ⌈L/(2ε)⌉`
  set i := ⌈L / (2 * eps K)⌉₊ with hi
  have hε := eps_pos hK
  have hε' := eps_le hK
  have hpow : (n : ℝ) * (1 - eps K) ^ i ≤ r := by
    have h1 : 1 - eps K ≤ Real.exp (-eps K) := by linarith [Real.add_one_le_exp (-eps K)]
    have h2 : (1 - eps K) ^ i ≤ Real.exp (-eps K) ^ i := pow_le_pow_left₀ (by linarith) h1 i
    rw [← Real.exp_nat_mul] at h2
    have h3 : (i : ℝ) * -eps K ≤ -(L / 2) := by
      have h4 := Nat.le_ceil (L / (2 * eps K))
      rw [← hi, div_le_iff₀ (by positivity)] at h4
      nlinarith
    have h5 : Real.exp (L / 2) = r := by rw [← hlogr, Real.exp_log (by linarith)]
    have h6 : (n : ℝ) * Real.exp (-(L / 2)) = r := by
      rw [Real.exp_neg, h5, hrn]
      field_simp
    calc (n : ℝ) * (1 - eps K) ^ i ≤ n * Real.exp (i * -eps K) :=
          mul_le_mul_of_nonneg_left h2 hn0.le
      _ ≤ n * Real.exp (-(L / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) hn0.le
      _ = r := h6
  have hI0 : Inv K n n ∅ := ⟨by simp, by simp; positivity⟩
  have hstA : stA n ∅ = primorial n := by simp [stA]
  have hres := key i n (by linarith) le_rfl hpow ∅ hI0 R (by rw [hstA]; exact hR)
  rw [hstA] at hres
  refine hres.mono (final_count hK hCl0 hC1 hL200 ?_ ?_ (Real.log_nonneg (by linarith)))
  · exact Real.log_le_log hn0 (by linarith)
  · have h1 : Real.log (r + 2) ≤ Real.log (2 * r) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith), hlogr] at h1
    have := Real.log_two_lt_d9
    linarith

end ShortSums
