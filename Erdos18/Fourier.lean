/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Defs

/-!
# The Fourier estimate at one prime (the core of Lemma 4 of the paper)

Let `h_i` be uniform on `T_i ⊆ ZMod q` and let the coefficients `c_i` be chosen independently and
uniformly from finite sets `Γ_i` of integers, those in `Γ_0` being units modulo `q`. If no residue
class modulo `q` contains more than a proportion `ρ_i` of `Γ_i`, then the expected one-sided total
variation distance between the law of `∑ c_i h_i` and the uniform distribution is at most
`√((q / |T_0|) ∏_{i ≥ 1} min(1, q ρ_i / |T_i|))`.

The lemmas before `section Prime` (Parseval, the character sums `charSum`, the energy
`nonzeroEnergy` and the bound `tvExcess_le_sqrt`) hold for every modulus `q` and are also used
modulo prime powers in `Erdos18/FourierPow.lean`.
-/

@[expose] public section

open Finset

namespace ShortSums

namespace FourierAux

/-! ### Auxiliary lemmas: character sums, Parseval, collision counts and averaging -/

variable {q : ℕ} [NeZero q]

lemma sq_norm_ofReal_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Orthogonality of the standard additive character of `ZMod q`. -/
lemma sum_stdAddChar_mul (b : ZMod q) :
    ∑ a : ZMod q, ZMod.stdAddChar (a * b) = if b = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar q)]
  simp [ZMod.card]

/-- Parseval's identity for the discrete Fourier transform of a real function on `ZMod q`. -/
lemma parseval_real (f : ZMod q → ℝ) :
    ∑ a : ZMod q, ‖∑ v : ZMod q, (f v : ℂ) * ZMod.stdAddChar (v * a)‖ ^ 2 =
      q * ∑ v, f v ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [sq_norm_ofReal_eq, map_sum, map_mul, Complex.conj_ofReal,
    ← AddChar.map_neg_eq_conj, sum_mul_sum]
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun v _ => Finset.sum_comm).trans ?_
  have h : ∀ v w : ZMod q, ∑ a : ZMod q, (f v : ℂ) * ZMod.stdAddChar (v * a) *
      ((f w : ℂ) * ZMod.stdAddChar (-(w * a))) =
      (f v : ℂ) * f w * (if v - w = 0 then (q : ℂ) else 0) := by
    intro v w
    rw [← sum_stdAddChar_mul (v - w), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [show a * (v - w) = v * a + -(w * a) by ring, AddChar.map_add_eq_mul]
    ring
  simp_rw [h, sub_eq_zero]
  simp [mul_sum]
  exact sum_congr rfl fun v _ => by ring

/-- The exponential sum `φ_T(a) = ∑_{t ∈ T} ψ(t a)`. -/
noncomputable def charSum (T : Finset (ZMod q)) (a : ZMod q) : ℂ :=
  ∑ t ∈ T, ZMod.stdAddChar (t * a)

lemma charSum_eq_sum_indicator (T : Finset (ZMod q)) (a : ZMod q) :
    charSum T a = ∑ v, (((if v ∈ T then 1 else 0 : ℝ)) : ℂ) * ZMod.stdAddChar (v * a) := by
  simp [charSum, apply_ite, ite_mul, Finset.sum_ite_mem]

/-- Parseval for `φ_T`: `∑_a ‖φ_T(a)‖² = q |T|`. -/
lemma sum_sq_norm_charSum (T : Finset (ZMod q)) :
    ∑ a, ‖charSum T a‖ ^ 2 = q * T.card := by
  simp_rw [charSum_eq_sum_indicator]
  rw [parseval_real]
  simp [ite_pow]

/-- Trivial bound `‖φ_T(a)‖ ≤ |T|`. -/
lemma norm_charSum_le (T : Finset (ZMod q)) (a : ZMod q) : ‖charSum T a‖ ≤ T.card := by
  unfold charSum
  refine (norm_sum_le _ _).trans ?_
  simp

lemma charSum_zero (T : Finset (ZMod q)) : charSum T 0 = T.card := by
  simp [charSum]

/-- The standard character turns finite sums into products. -/
lemma stdAddChar_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- The number `n_c(v)` of `h ∈ ∏ T_i` with `∑ c_i h_i = v`. -/
def fibreCount {n : ℕ} (c : Fin n → ℤ) (T : Fin n → Finset (ZMod q)) (v : ZMod q) : ℕ :=
  ((Fintype.piFinset T).filter (fun h => ∑ i, c i • h i = v)).card

/-- `∏_i φ_{T_i}(c_i a)` is the Fourier transform of the fibre-count function `n_c`. -/
lemma prod_charSum_eq {n : ℕ} (c : Fin n → ℤ) (T : Fin n → Finset (ZMod q)) (a : ZMod q) :
    ∏ i, charSum (T i) ((c i : ZMod q) * a) =
      ∑ v, ((fibreCount c T v : ℝ) : ℂ) * ZMod.stdAddChar (v * a) := by
  unfold charSum
  rw [Finset.prod_univ_sum]
  have h1 : ∀ h : Fin n → ZMod q, ∏ i, ZMod.stdAddChar (h i * ((c i : ZMod q) * a)) =
      ZMod.stdAddChar ((∑ i, c i • h i) * a) := by
    intro h
    rw [← stdAddChar_sum, Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]; ring
  simp_rw [h1]
  rw [← Finset.sum_fiberwise' (Fintype.piFinset T) (fun h => ∑ i, c i • h i)
    (fun v => ZMod.stdAddChar (v * a))]
  refine sum_congr rfl fun v _ => ?_
  simp [fibreCount]

/-- Collision identity: `∑_a ∏_i ‖φ_{T_i}(c_i a)‖² = q ∑_v n_c(v)²`. -/
lemma sum_prod_sq_norm_charSum {n : ℕ} (c : Fin n → ℤ) (T : Fin n → Finset (ZMod q)) :
    ∑ a, ∏ i, ‖charSum (T i) ((c i : ZMod q) * a)‖ ^ 2 = q * ∑ v, (fibreCount c T v : ℝ) ^ 2 := by
  simp_rw [Finset.prod_pow, ← norm_prod, prod_charSum_eq]
  exact parseval_real _

/-- The fibre counts sum to `N = ∏ |T_i|`. -/
lemma sum_fibreCount {n : ℕ} (c : Fin n → ℤ) (T : Fin n → Finset (ZMod q)) :
    ∑ v, (fibreCount c T v : ℝ) = ∏ i, ((T i).card : ℝ) := by
  have := Finset.card_eq_sum_card_fiberwise (f := fun h : Fin n → ZMod q => ∑ i, c i • h i)
    (s := Fintype.piFinset T) (t := univ) (fun _ _ => mem_univ _)
  rw [Fintype.card_piFinset] at this
  unfold fibreCount
  exact_mod_cast this.symm

/-- `∑_{a ≠ 0} ∏ᵢ ‖φ_{T_i}(c_i a)‖²`. -/
noncomputable def nonzeroEnergy {n : ℕ} (c : Fin n → ℤ) (T : Fin n → Finset (ZMod q)) : ℝ :=
  ∑ a ∈ univ.erase 0, ∏ i, ‖charSum (T i) ((c i : ZMod q) * a)‖ ^ 2

lemma nonzeroEnergy_nonneg {n : ℕ} (c : Fin n → ℤ) (T : Fin n → Finset (ZMod q)) :
    0 ≤ nonzeroEnergy c T :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _

/-- `∑_{a ≠ 0} ∏_i ‖φ_{T_i}(c_i a)‖² = q ∑_v n_c(v)² - N²`. -/
lemma nonzeroEnergy_eq {n : ℕ} (c : Fin n → ℤ) (T : Fin n → Finset (ZMod q)) :
    nonzeroEnergy c T = q * ∑ v, (fibreCount c T v : ℝ) ^ 2 - (∏ i, ((T i).card : ℝ)) ^ 2 := by
  unfold nonzeroEnergy
  rw [Finset.sum_erase_eq_sub (mem_univ _), sum_prod_sq_norm_charSum]
  simp [charSum_zero, Finset.prod_pow]

lemma max_zero_sq_le (x : ℝ) : (max 0 x) ^ 2 ≤ x ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h]; simpa using sq_nonneg x

/-- Cauchy–Schwarz: `tvExcess ≤ √(q ∑_v μ(v)² - 1) = √(∑_{a ≠ 0} ∏ ‖φ_i(c_i a)‖² / N²)`. -/
lemma tvExcess_le_sqrt {n : ℕ} (c : Fin n → ℤ) (T : Fin n → Finset (ZMod q))
    (hT : ∀ i, (T i).Nonempty) :
    tvExcess q c T ≤ √(nonzeroEnergy c T / (∏ i, ((T i).card : ℝ)) ^ 2) := by
  set N := ∏ i, ((T i).card : ℝ) with hN
  have hNpos : 0 < N := prod_pos fun i _ => by exact_mod_cast (hT i).card_pos
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hsum := sum_fibreCount c T
  rw [← hN] at hsum
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have h1 : tvExcess q c T = ∑ v, max 0 ((fibreCount c T v : ℝ) / N - 1 / q) := rfl
  rw [h1]
  calc (∑ v, max 0 ((fibreCount c T v : ℝ) / N - 1 / q)) ^ 2
      ≤ (univ : Finset (ZMod q)).card *
          ∑ v, (max 0 ((fibreCount c T v : ℝ) / N - 1 / q)) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ q * ∑ v, ((fibreCount c T v : ℝ) / N - 1 / q) ^ 2 := by
        rw [card_univ, ZMod.card]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => max_zero_sq_le _) hq.le
    _ = nonzeroEnergy c T / N ^ 2 := by
        rw [nonzeroEnergy_eq, ← hN]
        have : ∑ v, ((fibreCount c T v : ℝ) / N - 1 / q) ^ 2 =
            ∑ v, ((fibreCount c T v : ℝ) ^ 2 / N ^ 2 - (2 / (N * q)) * (fibreCount c T v : ℝ) +
              1 / (q : ℝ) ^ 2) :=
          sum_congr rfl fun v _ => by field_simp; ring
        rw [this, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, hsum, sum_const,
          card_univ, ZMod.card, nsmul_eq_mul]
        field_simp
        ring

lemma sum_sq_norm_charSum_le_card_sq (T : Finset (ZMod q)) (Γ : Finset ℤ) (a : ZMod q) :
    ∑ γ ∈ Γ, ‖charSum T ((γ : ZMod q) * a)‖ ^ 2 ≤ Γ.card * (T.card : ℝ) ^ 2 := by
  calc _ ≤ ∑ γ ∈ Γ, (T.card : ℝ) ^ 2 := sum_le_sum fun γ _ => by
          gcongr; exact norm_charSum_le _ _
    _ = _ := by simp

/-- Independence of the `c_i`: the sum over `c ∈ ∏ Γ_i` factorises for each frequency `a`. -/
lemma sum_nonzeroEnergy_eq {n : ℕ} (Γ : Fin n → Finset ℤ) (T : Fin n → Finset (ZMod q)) :
    ∑ c ∈ Fintype.piFinset Γ, nonzeroEnergy c T =
      ∑ a ∈ univ.erase 0, ∏ i, ∑ γ ∈ Γ i, ‖charSum (T i) ((γ : ZMod q) * a)‖ ^ 2 := by
  unfold nonzeroEnergy
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.prod_univ_sum]

omit [NeZero q] in
lemma card_mul_min_eq (g t ρ : ℝ) (ht : 0 < t) :
    g * min (t ^ 2) (ρ * q * t) = min 1 ((q : ℝ) * ρ / t) * t ^ 2 * g := by
  rw [min_mul_of_nonneg _ _ (sq_nonneg t), one_mul]
  have : (q : ℝ) * ρ / t * t ^ 2 = ρ * q * t := by field_simp
  rw [this, mul_comm]

section Prime

variable [Fact q.Prime]

/-- Parseval for `φ_T` along a nonzero dilation. -/
lemma sum_sq_norm_charSum_mul_right (T : Finset (ZMod q)) {b : ZMod q} (hb : b ≠ 0) :
    ∑ a, ‖charSum T (a * b)‖ ^ 2 = q * T.card := by
  rw [← sum_sq_norm_charSum T]
  exact Equiv.sum_comp (Equiv.mulRight₀ b hb) (fun a => ‖charSum T a‖ ^ 2)

lemma sum_sq_norm_charSum_mul_left (T : Finset (ZMod q)) {b : ZMod q} (hb : b ≠ 0) :
    ∑ a, ‖charSum T (b * a)‖ ^ 2 = q * T.card := by
  simp_rw [mul_comm b]
  exact sum_sq_norm_charSum_mul_right T hb

lemma sum_sq_norm_charSum_le_rho (T : Finset (ZMod q)) (Γ : Finset ℤ) (ρ : ℝ)
    (hρ : ∀ v : ZMod q, (((Γ.filter (fun γ : ℤ => ((γ : ZMod q)) = v)).card : ℕ) : ℝ) ≤
      ρ * Γ.card)
    {a : ZMod q} (ha : a ≠ 0) :
    ∑ γ ∈ Γ, ‖charSum T ((γ : ZMod q) * a)‖ ^ 2 ≤ Γ.card * (ρ * q * T.card) := by
  rw [← Finset.sum_fiberwise' Γ (fun γ : ℤ => (γ : ZMod q)) (fun v => ‖charSum T (v * a)‖ ^ 2)]
  calc ∑ v, ∑ γ ∈ Γ.filter (fun γ : ℤ => (γ : ZMod q) = v), ‖charSum T (v * a)‖ ^ 2
      = ∑ v, ((Γ.filter (fun γ : ℤ => (γ : ZMod q) = v)).card : ℝ) *
          ‖charSum T (v * a)‖ ^ 2 := by
        simp [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v, (ρ * Γ.card) * ‖charSum T (v * a)‖ ^ 2 :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hρ v) (sq_nonneg _)
    _ = Γ.card * (ρ * q * T.card) := by
        rw [← mul_sum, sum_sq_norm_charSum_mul_right T ha]; ring

/-- For `a ≠ 0`: `∑_{γ ∈ Γ} ‖φ_T(γ a)‖² ≤ |Γ| min(|T|², ρ q |T|)`. -/
lemma sum_sq_norm_charSum_le_min (T : Finset (ZMod q)) (Γ : Finset ℤ) (ρ : ℝ)
    (hρ : ∀ v : ZMod q, (((Γ.filter (fun γ : ℤ => ((γ : ZMod q)) = v)).card : ℕ) : ℝ) ≤
      ρ * Γ.card)
    {a : ZMod q} (ha : a ≠ 0) :
    ∑ γ ∈ Γ, ‖charSum T ((γ : ZMod q) * a)‖ ^ 2 ≤
      Γ.card * min ((T.card : ℝ) ^ 2) (ρ * q * T.card) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact le_min (sum_sq_norm_charSum_le_card_sq T Γ a) (sum_sq_norm_charSum_le_rho T Γ ρ hρ ha)

/-- For `Γ` consisting of units: `∑_{γ ∈ Γ} ∑_{a ≠ 0} ‖φ_T(γ a)‖² ≤ |Γ| q |T|`. -/
lemma sum_sum_sq_norm_charSum_le (T : Finset (ZMod q)) (Γ : Finset ℤ)
    (hΓ : ∀ γ ∈ Γ, (γ : ZMod q) ≠ 0) :
    ∑ γ ∈ Γ, ∑ a ∈ univ.erase 0, ‖charSum T ((γ : ZMod q) * a)‖ ^ 2 ≤
      Γ.card * (q * T.card) := by
  calc _ ≤ ∑ γ ∈ Γ, ∑ a, ‖charSum T ((γ : ZMod q) * a)‖ ^ 2 :=
        sum_le_sum fun γ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sq_nonneg _)
    _ = ∑ γ ∈ Γ, ((q : ℝ) * T.card) :=
        sum_congr rfl fun γ hγ => sum_sq_norm_charSum_mul_left T (hΓ γ hγ)
    _ = _ := by simp

lemma sum_nonzeroEnergy_le {s : ℕ} (T : Fin (s + 1) → Finset (ZMod q))
    (Γ : Fin (s + 1) → Finset ℤ) (h0 : ∀ γ ∈ Γ 0, (γ : ZMod q) ≠ 0) (ρ : Fin (s + 1) → ℝ)
    (hρ : ∀ i (v : ZMod q),
      ((((Γ i).filter (fun γ : ℤ => ((γ : ZMod q)) = v)).card : ℕ) : ℝ) ≤ ρ i * (Γ i).card)
    (hρ0 : ∀ i, 0 ≤ ρ i) :
    ∑ c ∈ Fintype.piFinset Γ, nonzeroEnergy c T ≤
      ((Γ 0).card * (q * (T 0).card)) * ∏ i : Fin s, ((Γ i.succ).card *
        min (((T i.succ).card : ℝ) ^ 2) (ρ i.succ * q * (T i.succ).card)) := by
  rw [sum_nonzeroEnergy_eq]
  set P := ∏ i : Fin s, ((Γ i.succ).card *
    min (((T i.succ).card : ℝ) ^ 2) (ρ i.succ * q * (T i.succ).card)) with hP_def
  have hP : 0 ≤ P := prod_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
    (le_min (sq_nonneg _) (mul_nonneg (mul_nonneg (hρ0 _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)))
  calc ∑ a ∈ univ.erase 0, ∏ i, ∑ γ ∈ Γ i, ‖charSum (T i) ((γ : ZMod q) * a)‖ ^ 2
      ≤ ∑ a ∈ univ.erase 0, (∑ γ ∈ Γ 0, ‖charSum (T 0) ((γ : ZMod q) * a)‖ ^ 2) * P := by
        refine sum_le_sum fun a ha => ?_
        rw [Fin.prod_univ_succ]
        refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _)
        exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => sq_nonneg _)
          (fun i _ => sum_sq_norm_charSum_le_min _ _ _ (hρ i.succ) (ne_of_mem_erase ha))
    _ = (∑ γ ∈ Γ 0, ∑ a ∈ univ.erase 0, ‖charSum (T 0) ((γ : ZMod q) * a)‖ ^ 2) * P := by
        rw [← sum_mul, sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_sum_sq_norm_charSum_le _ _ h0) hP

/-- The averaged Fourier bound, before taking square roots. -/
lemma avg_nonzeroEnergy_le {s : ℕ} (T : Fin (s + 1) → Finset (ZMod q))
    (hT : ∀ i, (T i).Nonempty) (Γ : Fin (s + 1) → Finset ℤ) (hΓ : ∀ i, (Γ i).Nonempty)
    (h0 : ∀ γ ∈ Γ 0, (γ : ZMod q) ≠ 0) (ρ : Fin (s + 1) → ℝ)
    (hρ : ∀ i (v : ZMod q),
      ((((Γ i).filter (fun γ : ℤ => ((γ : ZMod q)) = v)).card : ℕ) : ℝ) ≤ ρ i * (Γ i).card)
    (hρ0 : ∀ i, 0 ≤ ρ i) :
    avg (Fintype.piFinset Γ) (fun c => nonzeroEnergy c T / (∏ i, ((T i).card : ℝ)) ^ 2) ≤
      ((q : ℝ) / (T 0).card) * ∏ i : Fin s, min 1 ((q : ℝ) * ρ i.succ / (T i.succ).card) := by
  have hTpos : ∀ i, (0 : ℝ) < (T i).card := fun i => by exact_mod_cast (hT i).card_pos
  have hΓpos : ∀ i, (0 : ℝ) < (Γ i).card := fun i => by exact_mod_cast (hΓ i).card_pos
  unfold avg
  rw [← sum_div, Fintype.card_piFinset, Nat.cast_prod, div_div,
    div_le_iff₀ (mul_pos (pow_pos (prod_pos fun i _ => hTpos i) 2)
      (prod_pos fun i _ => hΓpos i))]
  refine (sum_nonzeroEnergy_le T Γ h0 ρ hρ hρ0).trans (le_of_eq ?_)
  simp_rw [card_mul_min_eq _ _ _ (hTpos _)]
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow, Fin.prod_univ_succ (fun i => ((T i).card : ℝ)),
    Fin.prod_univ_succ (fun i => ((Γ i).card : ℝ))]
  have := (hTpos 0).ne'
  field_simp

end Prime

end FourierAux

open FourierAux in
/-- **Fourier estimate.** The average over `c ∈ ∏ Γ_i` of the one-sided total variation distance
between the law of `∑ c_i h_i` (`h` uniform on `∏ T_i`) and the uniform law on `ZMod q` is at most
`√((q / |T_0|) ∏_{i ≥ 1} min(1, q ρ_i / |T_i|))`. -/
theorem avg_tvExcess_le (q : ℕ) [Fact q.Prime] {s : ℕ} (T : Fin (s + 1) → Finset (ZMod q))
    (hT : ∀ i, (T i).Nonempty) (Γ : Fin (s + 1) → Finset ℤ) (hΓ : ∀ i, (Γ i).Nonempty)
    (h0 : ∀ γ ∈ Γ 0, (γ : ZMod q) ≠ 0) (ρ : Fin (s + 1) → ℝ)
    (hρ : ∀ i (v : ZMod q),
      ((((Γ i).filter (fun γ : ℤ => ((γ : ZMod q)) = v)).card : ℕ) : ℝ) ≤ ρ i * (Γ i).card) :
    avg (Fintype.piFinset Γ) (fun c => tvExcess q c T) ≤
      Real.sqrt (((q : ℝ) / (T 0).card) *
        ∏ i : Fin s, min 1 ((q : ℝ) * ρ i.succ / (T i.succ).card)) := by
  have hρ0 : ∀ i, 0 ≤ ρ i := by
    intro i
    have hc : (0 : ℝ) < (Γ i).card := by exact_mod_cast (hΓ i).card_pos
    have h : (0 : ℝ) * (Γ i).card ≤ ρ i * (Γ i).card := by
      rw [zero_mul]; exact (Nat.cast_nonneg _).trans (hρ i 0)
    exact le_of_mul_le_mul_right h hc
  calc avg (Fintype.piFinset Γ) (fun c => tvExcess q c T)
      ≤ avg (Fintype.piFinset Γ)
          (fun c => √(nonzeroEnergy c T / (∏ i, ((T i).card : ℝ)) ^ 2)) :=
        avg_le_avg fun c _ => tvExcess_le_sqrt c T hT
    _ ≤ √(avg (Fintype.piFinset Γ)
          (fun c => nonzeroEnergy c T / (∏ i, ((T i).card : ℝ)) ^ 2)) :=
        avg_sqrt_le _ _ fun c _ => div_nonneg (nonzeroEnergy_nonneg c T) (sq_nonneg _)
    _ ≤ _ := Real.sqrt_le_sqrt (avg_nonzeroEnergy_le T hT Γ hΓ h0 ρ hρ hρ0)

end ShortSums
