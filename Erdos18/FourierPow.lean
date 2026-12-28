/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Fourier

/-!
# The Fourier estimate modulo a prime power (Lemma 4, one coordinate)

For `T i ⊆ ℤ/p^ℓ` whose reductions modulo each `p^j` (`1 ≤ j ≤ ℓ`) have fibres of relative size
at most `α i j`, and coefficients `c i` uniform on `Γ i` whose reductions modulo `p^j` have
fibres of relative size at most `ρ i j`, with `c 0` a unit, the average total-variation excess of
`∑ c i h i` (`h i` uniform on `T i`) is at most `(∑_j H_j)^{1/2}` with
`H_j = p^j α_0(j) ∏_{i ≥ 1} min(1, p^j α_i(j) ρ_i(j))`.

Proof: the nontrivial characters of `ℤ/p^ℓ` are `a ↦ e(a u / p^j)` with `1 ≤ j ≤ ℓ`, `u` a unit
mod `p^j`; these depend only on the reductions mod `p^j`. Parseval modulo `p^j` gives
`∑_b |φ_{T_i,j}(b)|² ≤ p^j α_i(j) |T_i|²` (`sum_sq_norm_charSumJ_le`), and multiplication by a
unit permutes the units.
-/

@[expose] public section

open Finset

namespace ShortSums

/-- Reduction from `ZMod (p ^ ℓ)` to `ZMod (p ^ j)`. -/
def redPow (p ℓ j : ℕ) (t : ZMod (p ^ ℓ)) : ZMod (p ^ j) := (t.val : ZMod (p ^ j))

namespace FourierPowAux

open FourierAux

section PrimePow

variable {p : ℕ} [Fact p.Prime]

/-- The embedding `u ↦ p^{ℓ-j} u` of `ZMod (p ^ j)` into `ZMod (p ^ ℓ)`. -/
def embJ (p ℓ j : ℕ) (u : ZMod (p ^ j)) : ZMod (p ^ ℓ) := ((u.val * p ^ (ℓ - j) : ℕ) : ZMod (p ^ ℓ))

lemma stdAddChar_natCast_mul_pow {ℓ j : ℕ} (hj : j ≤ ℓ) (n : ℕ) :
    (ZMod.stdAddChar (((n * p ^ (ℓ - j) : ℕ) : ZMod (p ^ ℓ))) : ℂ) =
      ZMod.stdAddChar ((n : ℕ) : ZMod (p ^ j)) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe, ← Int.cast_natCast (R := ZMod (p ^ j)),
    ZMod.stdAddChar_coe]
  congr 1
  rw [show p ^ ℓ = p ^ (ℓ - j) * p ^ j by rw [← pow_add, Nat.sub_add_cancel hj]]
  push_cast
  field_simp

lemma redPow_mul_intCast {ℓ j : ℕ} (hj : j ≤ ℓ) (t : ZMod (p ^ ℓ)) (γ : ℤ) :
    redPow p ℓ j (t * (γ : ZMod (p ^ ℓ))) = redPow p ℓ j t * (γ : ZMod (p ^ j)) := by
  have h : ∀ x : ZMod (p ^ ℓ), redPow p ℓ j x = ZMod.castHom (pow_dvd_pow p hj) _ x := by
    intro x
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rfl
  rw [h, h, map_mul, map_intCast]

lemma stdAddChar_mul_embJ {ℓ j : ℕ} (hj : j ≤ ℓ) (x : ZMod (p ^ ℓ)) (y : ZMod (p ^ j)) :
    (ZMod.stdAddChar (x * embJ p ℓ j y) : ℂ) = ZMod.stdAddChar (redPow p ℓ j x * y) := by
  have h1 : x * embJ p ℓ j y = (((x.val * y.val) * p ^ (ℓ - j) : ℕ) : ZMod (p ^ ℓ)) := by
    rw [embJ, mul_assoc, Nat.cast_mul (x.val), ZMod.natCast_zmod_val]
  rw [h1, stdAddChar_natCast_mul_pow hj, Nat.cast_mul, ZMod.natCast_zmod_val]
  rfl

/-- `φ_{T,j}(b) = ∑_{t ∈ T} ψ_j(t b)`, an exponential sum modulo `p ^ j`. -/
noncomputable def charSumJ (ℓ j : ℕ) (T : Finset (ZMod (p ^ ℓ))) (b : ZMod (p ^ j)) : ℂ :=
  ∑ t ∈ T, ZMod.stdAddChar (redPow p ℓ j t * b)

lemma charSum_mul_embJ {ℓ j : ℕ} (hj : j ≤ ℓ) (T : Finset (ZMod (p ^ ℓ))) (γ : ℤ)
    (u : ZMod (p ^ j)) :
    charSum T ((γ : ZMod (p ^ ℓ)) * embJ p ℓ j u) = charSumJ ℓ j T ((γ : ZMod (p ^ j)) * u) := by
  unfold charSum charSumJ
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, stdAddChar_mul_embJ hj, redPow_mul_intCast hj, mul_assoc]

/-- The fibre counts `n_j(v) = #{t ∈ T : t ≡ v (mod p^j)}`. -/
def fibJ (ℓ j : ℕ) (T : Finset (ZMod (p ^ ℓ))) (v : ZMod (p ^ j)) : ℕ :=
  (T.filter (fun t => redPow p ℓ j t = v)).card

lemma charSumJ_eq (ℓ j : ℕ) (T : Finset (ZMod (p ^ ℓ))) (b : ZMod (p ^ j)) :
    charSumJ ℓ j T b = ∑ v, ((fibJ ℓ j T v : ℝ) : ℂ) * ZMod.stdAddChar (v * b) := by
  unfold charSumJ
  rw [← Finset.sum_fiberwise' T (fun t => redPow p ℓ j t) (fun v => ZMod.stdAddChar (v * b))]
  refine sum_congr rfl fun v _ => ?_
  simp [fibJ]

lemma sum_sq_norm_charSumJ_le (ℓ j : ℕ) (T : Finset (ZMod (p ^ ℓ))) (α : ℝ)
    (hα : ∀ v, (fibJ ℓ j T v : ℝ) ≤ α * T.card) :
    ∑ b, ‖charSumJ ℓ j T b‖ ^ 2 ≤ (p : ℝ) ^ j * (α * (T.card : ℝ) ^ 2) := by
  simp_rw [charSumJ_eq]
  rw [parseval_real]
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum : ∑ v, (fibJ ℓ j T v : ℝ) = T.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun t => redPow p ℓ j t)
      (s := T) (t := univ) (fun _ _ => mem_univ _)
    unfold fibJ
    exact_mod_cast this.symm
  calc ∑ v, (fibJ ℓ j T v : ℝ) ^ 2 ≤ ∑ v, (fibJ ℓ j T v : ℝ) * (α * T.card) :=
        sum_le_sum fun v _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (hα v) (Nat.cast_nonneg _)
    _ = α * (T.card : ℝ) ^ 2 := by rw [← sum_mul, hsum]; ring

lemma norm_charSumJ_le (ℓ j : ℕ) (T : Finset (ZMod (p ^ ℓ))) (b : ZMod (p ^ j)) :
    ‖charSumJ ℓ j T b‖ ≤ T.card := by
  unfold charSumJ
  refine (norm_sum_le _ _).trans ?_
  simp

/-- For a unit `u` mod `p ^ j`: `∑_{γ ∈ Γ} ‖φ_{T,j}(γ u)‖² ≤ |Γ| |T|² min(1, p^j α ρ)`. -/
lemma sum_sq_norm_charSumJ_unit_le (ℓ j : ℕ) (T : Finset (ZMod (p ^ ℓ))) (α : ℝ)
    (hα : ∀ v, (fibJ ℓ j T v : ℝ) ≤ α * T.card) (Γ : Finset ℤ) (ρ : ℝ)
    (hρ : ∀ v : ZMod (p ^ j),
      (((Γ.filter (fun γ : ℤ => ((γ : ZMod (p ^ j))) = v)).card : ℕ) : ℝ) ≤ ρ * Γ.card)
    {u : ZMod (p ^ j)} (hu : IsUnit u) :
    ∑ γ ∈ Γ, ‖charSumJ ℓ j T ((γ : ZMod (p ^ j)) * u)‖ ^ 2 ≤
      Γ.card * ((T.card : ℝ) ^ 2 * min 1 ((p : ℝ) ^ j * α * ρ)) := by
  rw [mul_min_of_nonneg _ _ (sq_nonneg _), mul_one, mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  refine le_min ?_ ?_
  · calc _ ≤ ∑ γ ∈ Γ, (T.card : ℝ) ^ 2 := sum_le_sum fun γ _ => by
          gcongr; exact norm_charSumJ_le _ _ _ _
      _ = _ := by simp
  · rw [← Finset.sum_fiberwise' Γ (fun γ : ℤ => (γ : ZMod (p ^ j)))
      (fun v => ‖charSumJ ℓ j T (v * u)‖ ^ 2)]
    have hρ0 : 0 ≤ ρ * Γ.card := (Nat.cast_nonneg _).trans (hρ 0)
    calc ∑ v, ∑ γ ∈ Γ.filter (fun γ : ℤ => (γ : ZMod (p ^ j)) = v),
          ‖charSumJ ℓ j T (v * u)‖ ^ 2
        = ∑ v, ((Γ.filter (fun γ : ℤ => (γ : ZMod (p ^ j)) = v)).card : ℝ) *
            ‖charSumJ ℓ j T (v * u)‖ ^ 2 := by
          simp [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v, (ρ * Γ.card) * ‖charSumJ ℓ j T (v * u)‖ ^ 2 :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hρ v) (sq_nonneg _)
      _ = (ρ * Γ.card) * ∑ b, ‖charSumJ ℓ j T b‖ ^ 2 := by
          rw [← mul_sum, ← Equiv.sum_comp (Units.mulRight hu.unit)
            (fun b => ‖charSumJ ℓ j T b‖ ^ 2)]
          simp only [Units.mulRight_apply, IsUnit.unit_spec]
      _ ≤ (ρ * Γ.card) * ((p : ℝ) ^ j * (α * (T.card : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_sq_norm_charSumJ_le ℓ j T α hα) hρ0
      _ = _ := by ring

/-- For `Γ` consisting of units mod `p ^ j`:
`∑_{u unit} ∑_{γ ∈ Γ} ‖φ_{T,j}(γ u)‖² ≤ |Γ| p^j α |T|²`. -/
lemma sum_units_sum_sq_norm_charSumJ_le (ℓ j : ℕ) (T : Finset (ZMod (p ^ ℓ))) (α : ℝ)
    (hα : ∀ v, (fibJ ℓ j T v : ℝ) ≤ α * T.card) (Γ : Finset ℤ)
    (hΓ : ∀ γ ∈ Γ, IsUnit (γ : ZMod (p ^ j))) :
    ∑ u ∈ univ.filter (fun u : ZMod (p ^ j) => IsUnit u),
        ∑ γ ∈ Γ, ‖charSumJ ℓ j T ((γ : ZMod (p ^ j)) * u)‖ ^ 2 ≤
      Γ.card * ((p : ℝ) ^ j * (α * (T.card : ℝ) ^ 2)) := by
  rw [sum_comm]
  calc _ ≤ ∑ γ ∈ Γ, ∑ u, ‖charSumJ ℓ j T ((γ : ZMod (p ^ j)) * u)‖ ^ 2 :=
        sum_le_sum fun γ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sq_nonneg _)
    _ = ∑ γ ∈ Γ, ∑ b, ‖charSumJ ℓ j T b‖ ^ 2 :=
        sum_congr rfl fun γ hγ => Equiv.sum_comp (Units.mulLeft (hΓ γ hγ).unit)
          (fun b => ‖charSumJ ℓ j T b‖ ^ 2)
    _ ≤ ∑ γ ∈ Γ, ((p : ℝ) ^ j * (α * (T.card : ℝ) ^ 2)) :=
        sum_le_sum fun γ _ => sum_sq_norm_charSumJ_le ℓ j T α hα
    _ = _ := by simp

/-- Every nonzero `a ∈ ZMod (p ^ ℓ)` is `p^{ℓ-j} u` with `1 ≤ j ≤ ℓ` and `u` a unit mod `p ^ j`. -/
lemma exists_embJ {ℓ : ℕ} (a : ZMod (p ^ ℓ)) (ha : a ≠ 0) :
    ∃ j ∈ Icc 1 ℓ, ∃ u : ZMod (p ^ j), IsUnit u ∧ embJ p ℓ j u = a := by
  have hp := (Fact.out : p.Prime)
  have hn : a.val ≠ 0 := (ZMod.val_ne_zero a).mpr ha
  have hlt : a.val < p ^ ℓ := ZMod.val_lt a
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at he; exact hn he)
  have hel : e < ℓ := by
    have : p ^ e < p ^ ℓ := lt_of_le_of_lt (he ▸ Nat.le_mul_of_pos_right _ hm0) hlt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp this
  have hmlt : m < p ^ (ℓ - e) := by
    have h2 : p ^ ℓ = p ^ e * p ^ (ℓ - e) := by rw [← pow_add, Nat.add_sub_cancel' hel.le]
    have h3 : p ^ e * m < p ^ e * p ^ (ℓ - e) := by rw [← he, ← h2]; exact hlt
    exact Nat.lt_of_mul_lt_mul_left h3
  refine ⟨ℓ - e, mem_Icc.mpr ⟨by omega, by omega⟩, (m : ZMod (p ^ (ℓ - e))), ?_, ?_⟩
  · exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hm
  · rw [embJ, ZMod.val_natCast_of_lt hmlt, Nat.sub_sub_self hel.le, mul_comm, ← he,
      ZMod.natCast_zmod_val]

lemma sum_erase_zero_le_sum_embJ {ℓ : ℕ} (F : ZMod (p ^ ℓ) → ℝ) (hF : ∀ a, 0 ≤ F a) :
    ∑ a ∈ univ.erase 0, F a ≤
      ∑ j ∈ Icc 1 ℓ, ∑ u ∈ univ.filter (fun u : ZMod (p ^ j) => IsUnit u), F (embJ p ℓ j u) := by
  rw [← Finset.sum_sigma (Icc 1 ℓ) (fun j => univ.filter (fun u : ZMod (p ^ j) => IsUnit u))
    (fun x => F (embJ p ℓ x.1 x.2))]
  refine le_trans ?_ (Finset.sum_image_le_of_nonneg (fun _ _ => hF _))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hF _)
  intro a ha
  obtain ⟨j, hj, u, hu, rfl⟩ := exists_embJ a (ne_of_mem_erase ha)
  exact mem_image.mpr ⟨⟨j, u⟩, mem_sigma.mpr ⟨hj, by simpa using hu⟩, rfl⟩

lemma isUnit_intCast_of_not_dvd (j : ℕ) {γ : ℤ} (h : ¬ (p : ℤ) ∣ γ) :
    IsUnit (γ : ZMod (p ^ j)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  have : IsCoprime (p : ℤ) γ :=
    (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).irreducible.coprime_iff_not_dvd.mpr h
  push_cast
  exact this.pow_left

end PrimePow

end FourierPowAux

open FourierAux FourierPowAux in
/-- **Fourier estimate modulo `p ^ ℓ`**, the estimate at one coordinate in Lemma 4. Suppose that for
`1 ≤ j ≤ ℓ` every class modulo `p ^ j` contains at most `α i j |T i|` elements of `T i` and at
most `ρ i j |Γ i|` elements of `Γ i`, and that no element of `Γ 0` is divisible by `p`. Then the
average over `c ∈ ∏ Γ i` of `tvExcess (p ^ ℓ) c T` is at most
`(∑_{j=1}^ℓ p^j α_0(j) ∏_{i ≥ 1} min(1, p^j α_i(j) ρ_i(j)))^{1/2}`. -/
theorem avg_tvExcess_le_primePow (p ℓ : ℕ) [Fact p.Prime] [NeZero (p ^ ℓ)] {s : ℕ}
    (T : Fin (s + 1) → Finset (ZMod (p ^ ℓ))) (hT : ∀ i, (T i).Nonempty)
    (α : Fin (s + 1) → ℕ → ℝ)
    (hα : ∀ i, ∀ j ∈ Finset.Icc 1 ℓ, ∀ v : ZMod (p ^ j),
      ((((T i).filter (fun t => redPow p ℓ j t = v)).card : ℕ) : ℝ) ≤ α i j * (T i).card)
    (Γ : Fin (s + 1) → Finset ℤ) (hΓ : ∀ i, (Γ i).Nonempty)
    (h0 : ∀ γ ∈ Γ 0, ¬ (p : ℤ) ∣ γ)
    (ρ : Fin (s + 1) → ℕ → ℝ)
    (hρ : ∀ i, ∀ j ∈ Finset.Icc 1 ℓ, ∀ v : ZMod (p ^ j),
      ((((Γ i).filter (fun γ : ℤ => ((γ : ZMod (p ^ j))) = v)).card : ℕ) : ℝ) ≤
        ρ i j * (Γ i).card) :
    avg (Fintype.piFinset Γ) (fun c => tvExcess (p ^ ℓ) c T) ≤
      Real.sqrt (∑ j ∈ Finset.Icc 1 ℓ, (p : ℝ) ^ j * α 0 j *
        ∏ i : Fin s, min 1 ((p : ℝ) ^ j * α i.succ j * ρ i.succ j)) := by
  have hTpos : ∀ i, (0 : ℝ) < (T i).card := fun i => by exact_mod_cast (hT i).card_pos
  have hΓpos : ∀ i, (0 : ℝ) < (Γ i).card := fun i => by exact_mod_cast (hΓ i).card_pos
  have hα0 : ∀ i, ∀ j ∈ Finset.Icc 1 ℓ, 0 ≤ α i j := fun i j hj =>
    le_of_mul_le_mul_right (by rw [zero_mul]; exact (Nat.cast_nonneg _).trans (hα i j hj 0))
      (hTpos i)
  have hρ0 : ∀ i, ∀ j ∈ Finset.Icc 1 ℓ, 0 ≤ ρ i j := fun i j hj =>
    le_of_mul_le_mul_right (by rw [zero_mul]; exact (Nat.cast_nonneg _).trans (hρ i j hj 0))
      (hΓpos i)
  set N := ∏ i, ((T i).card : ℝ) with hN
  set G := ∏ i, ((Γ i).card : ℝ) with hG
  have hNpos : 0 < N := prod_pos fun i _ => hTpos i
  have hGpos : 0 < G := prod_pos fun i _ => hΓpos i
  have hstep : ∀ j ∈ Icc 1 ℓ, ∑ u ∈ univ.filter (fun u : ZMod (p ^ j) => IsUnit u),
      ∏ i, ∑ γ ∈ Γ i, ‖charSum (T i) ((γ : ZMod (p ^ ℓ)) * embJ p ℓ j u)‖ ^ 2 ≤
      ((p : ℝ) ^ j * α 0 j * ∏ i : Fin s, min 1 ((p : ℝ) ^ j * α i.succ j * ρ i.succ j)) *
        (G * N ^ 2) := by
    intro j hj
    have hjl : j ≤ ℓ := (mem_Icc.mp hj).2
    simp_rw [charSum_mul_embJ hjl]
    set P := ∏ i : Fin s, ((Γ i.succ).card * (((T i.succ).card : ℝ) ^ 2 *
      min 1 ((p : ℝ) ^ j * α i.succ j * ρ i.succ j))) with hP
    have hP0 : 0 ≤ P := prod_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (sq_nonneg _) (le_min zero_le_one (mul_nonneg (mul_nonneg (by positivity)
        (hα0 _ j hj)) (hρ0 _ j hj))))
    calc ∑ u ∈ univ.filter (fun u : ZMod (p ^ j) => IsUnit u),
          ∏ i, ∑ γ ∈ Γ i, ‖charSumJ ℓ j (T i) ((γ : ZMod (p ^ j)) * u)‖ ^ 2
        ≤ ∑ u ∈ univ.filter (fun u : ZMod (p ^ j) => IsUnit u),
          (∑ γ ∈ Γ 0, ‖charSumJ ℓ j (T 0) ((γ : ZMod (p ^ j)) * u)‖ ^ 2) * P := by
          refine sum_le_sum fun u hu => ?_
          rw [Fin.prod_univ_succ]
          refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _)
          exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => sq_nonneg _)
            (fun i _ => sum_sq_norm_charSumJ_unit_le ℓ j (T i.succ) (α i.succ j)
              (fun v => hα _ j hj v) (Γ i.succ) (ρ i.succ j) (hρ _ j hj) (mem_filter.mp hu).2)
      _ = (∑ u ∈ univ.filter (fun u : ZMod (p ^ j) => IsUnit u),
          ∑ γ ∈ Γ 0, ‖charSumJ ℓ j (T 0) ((γ : ZMod (p ^ j)) * u)‖ ^ 2) * P := by
          rw [sum_mul]
      _ ≤ ((Γ 0).card * ((p : ℝ) ^ j * (α 0 j * ((T 0).card : ℝ) ^ 2))) * P :=
          mul_le_mul_of_nonneg_right (sum_units_sum_sq_norm_charSumJ_le ℓ j (T 0) (α 0 j)
            (fun v => hα 0 j hj v) (Γ 0) (fun γ hγ => isUnit_intCast_of_not_dvd j (h0 γ hγ)))
            hP0
      _ = _ := by
          rw [hP, hN, hG, Fin.prod_univ_succ (fun i => ((Γ i).card : ℝ)),
            Fin.prod_univ_succ (fun i => ((T i).card : ℝ)), prod_mul_distrib,
            prod_mul_distrib, prod_pow]
          ring
  have key : ∑ c ∈ Fintype.piFinset Γ, nonzeroEnergy c T ≤
      (∑ j ∈ Finset.Icc 1 ℓ, (p : ℝ) ^ j * α 0 j *
        ∏ i : Fin s, min 1 ((p : ℝ) ^ j * α i.succ j * ρ i.succ j)) * (G * N ^ 2) := by
    rw [sum_nonzeroEnergy_eq, sum_mul]
    refine (sum_erase_zero_le_sum_embJ _ fun a => prod_nonneg fun i _ =>
      sum_nonneg fun _ _ => sq_nonneg _).trans ?_
    exact sum_le_sum hstep
  have havg : avg (Fintype.piFinset Γ) (fun c => nonzeroEnergy c T / N ^ 2) ≤
      ∑ j ∈ Finset.Icc 1 ℓ, (p : ℝ) ^ j * α 0 j *
        ∏ i : Fin s, min 1 ((p : ℝ) ^ j * α i.succ j * ρ i.succ j) := by
    unfold avg
    rw [← sum_div, Fintype.card_piFinset, Nat.cast_prod, ← hG, div_div,
      div_le_iff₀ (by positivity), mul_comm (N ^ 2)]
    exact key
  calc avg (Fintype.piFinset Γ) (fun c => tvExcess (p ^ ℓ) c T)
      ≤ avg (Fintype.piFinset Γ) (fun c => √(nonzeroEnergy c T / N ^ 2)) :=
        avg_le_avg fun c _ => tvExcess_le_sqrt c T hT
    _ ≤ √(avg (Fintype.piFinset Γ) (fun c => nonzeroEnergy c T / N ^ 2)) :=
        avg_sqrt_le _ _ fun c _ => div_nonneg (nonzeroEnergy_nonneg c T) (sq_nonneg _)
    _ ≤ _ := Real.sqrt_le_sqrt havg

end ShortSums
