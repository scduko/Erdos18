/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Trees

/-!
# The hybrid argument (Lemma 4 of the paper)

We replace the coordinates of `Y = ∑ c_i X_i` by independent uniform residues one at a time,
conditioning on the earlier coordinates of the `X_i`. The conditional distribution at coordinate
`j` is uniform on a head set of `E i`, and if `E i` has shape `P i` this head set satisfies
`P i j`. So a bound `β j` on the expected one-sided total variation distance at coordinate `j`,
for all such head sets, bounds the expected density of the sumset from below by `1 - ∑ j, β j`.
For uniform trees (`Realizes b E`) the head sets are the sets of size `b j`
(`Realizes.hasShape`).

The proof is by induction on `k` (`HybridAux.hybrid_aux`), with a pointwise error term
`Err c = tvExcess (q 0) c H + avg_{h ∈ ∏ H} Err_h c`, where `H i` is the set of first coordinates
of `E i` and `Err_h` is the error term for the fibres above `h`.
-/

@[expose] public section

open Finset

namespace ShortSums

namespace HybridAux

/-- The average of a constant over a nonempty finset. -/
theorem avg_const {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (a : ℝ) :
    avg S (fun _ => a) = a := by
  unfold avg
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [sum_const, nsmul_eq_mul]; field_simp

/-- Additivity of `avg`. -/
theorem avg_add {ι : Type*} (S : Finset ι) (f g : ι → ℝ) :
    avg S (fun x => f x + g x) = avg S f + avg S g := by
  unfold avg; rw [sum_add_distrib, add_div]

/-- Two finite averages commute. -/
theorem avg_comm {ι κ : Type*} (S : Finset ι) (T : Finset κ) (f : ι → κ → ℝ) :
    avg S (fun x => avg T (fun y => f x y)) = avg T (fun y => avg S (fun x => f x y)) := by
  unfold avg
  rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]

/-- An average of values bounded by `a` over a nonempty finset is at most `a`. -/
theorem avg_le_of_le {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {f : ι → ℝ} {a : ℝ}
    (h : ∀ x ∈ S, f x ≤ a) : avg S f ≤ a := by
  calc avg S f ≤ avg S (fun _ => a) := avg_le_avg h
    _ = a := avg_const hS a

/-- `avg (P * (1 - f)) = P * (1 - avg f)` over a nonempty finset. -/
theorem avg_one_sub_mul {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (P : ℝ) (f : ι → ℝ) :
    avg S (fun x => P * (1 - f x)) = P * (1 - avg S f) := by
  unfold avg
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp

/-- For `0 ≤ F ≤ 1`: `μ F - max 0 (μ - r) ≤ F r`. -/
theorem pointwise_ineq {F μ r : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    μ * F - max 0 (μ - r) ≤ F * r := by
  have h1 : 0 ≤ max 0 (μ - r) := le_max_left _ _
  have h2 : μ - r ≤ max 0 (μ - r) := le_max_right _ _
  nlinarith [mul_nonneg (sub_nonneg.2 hF1) h1, mul_nonneg hF0 (sub_nonneg.2 h2)]

/-- The averaging step of the hybrid argument: if `a h ≤ F (g h)` with `0 ≤ F ≤ 1`, then the
average of `a` over `H`, minus the one-sided total variation distance between the law of `g`
(for `h` uniform on `H`) and the constant density `r`, is at most `∑ y, F y * r`. -/
theorem abstract_ineq {Y ι : Type*} [Fintype Y] [DecidableEq Y] (r : ℝ) (F : Y → ℝ)
    (hF0 : ∀ y, 0 ≤ F y) (hF1 : ∀ y, F y ≤ 1) (H : Finset ι) (hH : H.Nonempty) (g : ι → Y)
    (a : ι → ℝ) (ha : ∀ h ∈ H, a h ≤ F (g h)) :
    (∑ h ∈ H, a h) / H.card -
        ∑ y, max 0 (((H.filter (fun h => g h = y)).card : ℝ) / H.card - r) ≤
      ∑ y, F y * r := by
  have hN : (0 : ℝ) < H.card := by exact_mod_cast hH.card_pos
  have key : ∑ h ∈ H, F (g h) = ∑ y, ((H.filter (fun h => g h = y)).card : ℝ) * F y := by
    rw [← Finset.sum_fiberwise' H g F]
    refine sum_congr rfl (fun y _ => ?_)
    rw [sum_const, nsmul_eq_mul]
  calc (∑ h ∈ H, a h) / H.card -
        ∑ y, max 0 (((H.filter (fun h => g h = y)).card : ℝ) / H.card - r)
      ≤ (∑ h ∈ H, F (g h)) / H.card -
        ∑ y, max 0 (((H.filter (fun h => g h = y)).card : ℝ) / H.card - r) := by
        gcongr with h hh
        exact ha h hh
    _ = ∑ y, ((((H.filter (fun h => g h = y)).card : ℝ) / H.card) * F y -
          max 0 (((H.filter (fun h => g h = y)).card : ℝ) / H.card - r)) := by
        rw [key, sum_div, ← sum_sub_distrib]
        refine sum_congr rfl (fun y _ => ?_)
        ring
    _ ≤ ∑ y, F y * r := sum_le_sum (fun y _ => pointwise_ineq (hF0 y) (hF1 y))

variable {k s : ℕ}

/-- Prepending `∑ i, c i • h i` to an element of the sumset of the fibres above `h` gives an
element of the sumset. -/
theorem cons_mem_sumset (q : Fin (k + 1) → ℕ) (c : Fin s → ℤ)
    (E : Fin s → Finset ((j : Fin (k + 1)) → ZMod (q j)))
    (h : Fin s → ZMod (q 0)) (z : (j : Fin k) → ZMod (q j.succ))
    (hz : z ∈ sumset (fun j => q j.succ) c (fun i => fiber (E i) (h i))) :
    (Fin.cons (∑ i, c i • h i) z : (j : Fin (k + 1)) → ZMod (q j)) ∈ sumset q c E := by
  unfold sumset at hz ⊢
  obtain ⟨e', he', rfl⟩ := mem_image.1 hz
  rw [Fintype.mem_piFinset] at he'
  have : ∀ i, ∃ x ∈ E i, x 0 = h i ∧ Fin.tail x = e' i := by
    intro i
    have := he' i
    unfold fiber at this
    simp only [mem_image, mem_filter] at this
    obtain ⟨x, ⟨hx, hx0⟩, hxt⟩ := this
    exact ⟨x, hx, hx0, hxt⟩
  choose x hxE hx0 hxt using this
  refine mem_image.2 ⟨x, Fintype.mem_piFinset.2 hxE, ?_⟩
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Finset.sum_apply, hx0]
  · simp [Finset.sum_apply, ← hxt, Fin.tail]

/-- The sumset of the fibres above `h` is at most as large as the fibre of the sumset above
`∑ i, c i • h i`. -/
theorem card_sumset_fiber_le (q : Fin (k + 1) → ℕ) (c : Fin s → ℤ)
    (E : Fin s → Finset ((j : Fin (k + 1)) → ZMod (q j))) (h : Fin s → ZMod (q 0)) :
    (sumset (fun j => q j.succ) c (fun i => fiber (E i) (h i))).card ≤
      ((sumset q c E).filter (fun x => x 0 = ∑ i, c i • h i)).card := by
  refine card_le_card_of_injOn
    (fun z => (Fin.cons (∑ i, c i • h i) z : (j : Fin (k + 1)) → ZMod (q j))) ?_ ?_
  · intro z hz
    simp only [coe_filter, Set.mem_ofPred_eq, Fin.cons_zero, and_true]
    exact cons_mem_sumset q c E h z hz
  · intro z _ z' _ hzz
    exact Fin.cons_right_injective _ hzz

/-- A set of `(k+1)`-tuples with constant first coordinate has at most `∏ j, q (j+1)` elements. -/
theorem card_filter_zero_le (q : Fin (k + 1) → ℕ) [∀ j, NeZero (q j)]
    (S : Finset ((j : Fin (k + 1)) → ZMod (q j))) (y : ZMod (q 0)) :
    (S.filter (fun x => x 0 = y)).card ≤ ∏ j : Fin k, q j.succ := by
  have : (S.filter (fun x => x 0 = y)).card ≤
      (univ : Finset ((j : Fin k) → ZMod (q j.succ))).card := by
    refine card_le_card_of_injOn Fin.tail (fun _ _ => by simp) ?_
    intro x hx x' hx' hxx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hx'
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', hxx, hx.2, hx'.2]
  simpa [Fintype.card_pi, ZMod.card] using this

/-- Splitting a set of tuples according to the first coordinate. -/
theorem card_eq_sum_filter_zero (q : Fin (k + 1) → ℕ) [∀ j, NeZero (q j)]
    (S : Finset ((j : Fin (k + 1)) → ZMod (q j))) :
    S.card = ∑ y : ZMod (q 0), (S.filter (fun x => x 0 = y)).card :=
  card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)

/-- The inductive step of the hybrid argument for a fixed coefficient vector `c`. -/
theorem step_ineq (q : Fin (k + 1) → ℕ) [∀ j, NeZero (q j)] (c : Fin s → ℤ)
    (E : Fin s → Finset ((j : Fin (k + 1)) → ZMod (q j))) (H : Fin s → Finset (ZMod (q 0)))
    (hHne : (Fintype.piFinset H).Nonempty) (Err' : (Fin s → ZMod (q 0)) → ℝ)
    (hErr' : ∀ h ∈ Fintype.piFinset H, 1 - Err' h ≤
      ((sumset (fun j => q j.succ) c (fun i => fiber (E i) (h i))).card : ℝ) /
        ∏ j : Fin k, (q j.succ : ℝ)) :
    1 - (tvExcess (q 0) c H + avg (Fintype.piFinset H) Err') ≤
      ((sumset q c E).card : ℝ) / ∏ j, (q j : ℝ) := by
  set P : ℝ := ∏ j : Fin k, (q j.succ : ℝ) with hPdef
  have hP : 0 < P := prod_pos fun j _ => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hq0 : (0 : ℝ) < q 0 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  set V := sumset q c E with hV
  set F : ZMod (q 0) → ℝ := fun y => ((V.filter (fun x => x 0 = y)).card : ℝ) / P with hF
  have hF0 : ∀ y, 0 ≤ F y := fun y => div_nonneg (Nat.cast_nonneg _) hP.le
  have hF1 : ∀ y, F y ≤ 1 := by
    intro y
    rw [hF, div_le_one hP, hPdef]
    exact_mod_cast card_filter_zero_le q V y
  have key := abstract_ineq (1 / (q 0 : ℝ)) F hF0 hF1 (Fintype.piFinset H) hHne
    (fun h => ∑ i, c i • h i) (fun h => 1 - Err' h) (fun h hh => by
      refine (hErr' h hh).trans ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_sumset_fiber_le q c E h) hP.le)
  have hN : ((Fintype.piFinset H).card : ℝ) ≠ 0 := by exact_mod_cast hHne.card_pos.ne'
  have e1 : (∑ h ∈ Fintype.piFinset H, (1 - Err' h)) / ((Fintype.piFinset H).card : ℝ) =
      1 - avg (Fintype.piFinset H) Err' := by
    unfold avg
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    field_simp
  have e2 : ∑ y : ZMod (q 0), max 0
      ((((Fintype.piFinset H).filter (fun h => ∑ i, c i • h i = y)).card : ℝ) /
        ((Fintype.piFinset H).card : ℝ) - 1 / (q 0 : ℝ)) = tvExcess (q 0) c H := by
    unfold tvExcess
    rw [Fintype.card_piFinset, Nat.cast_prod]
  have e3 : ∑ y, F y * (1 / (q 0 : ℝ)) = (V.card : ℝ) / ∏ j, (q j : ℝ) := by
    rw [Fin.prod_univ_succ, ← hPdef, card_eq_sum_filter_zero q V, Nat.cast_sum, ← sum_mul,
      hF, ← sum_div, div_mul_div_comm, mul_one, mul_comm P]
  rw [e1, e2, e3] at key
  linarith

/-- The hybrid argument with a pointwise error term `Err c`, by induction on `k`. -/
theorem hybrid_aux (Γ : Fin s → Finset ℤ) :
    ∀ (k : ℕ) (q : Fin k → ℕ) [∀ j, NeZero (q j)]
    (P : Fin s → (j : Fin k) → Finset (ZMod (q j)) → Prop)
    (E : Fin s → Finset ((j : Fin k) → ZMod (q j)))
    (_hE : ∀ i, HasShape (P i) (E i)) (β : Fin k → ℝ)
    (_hβ : ∀ j (T : Fin s → Finset (ZMod (q j))), (∀ i, P i j (T i)) →
      avg (Fintype.piFinset Γ) (fun c => tvExcess (q j) c T) ≤ β j),
    ∃ Err : (Fin s → ℤ) → ℝ,
      (∀ c, 1 - Err c ≤ ((sumset q c E).card : ℝ) / ∏ j, (q j : ℝ)) ∧
        avg (Fintype.piFinset Γ) Err ≤ ∑ j, β j
  | 0, q, _, P, E, hE, β, hβ => by
    refine ⟨fun _ => 0, fun c => ?_, ?_⟩
    · have hE0 : ∀ i, (E i).Nonempty := fun i => hE i
      have hne : (sumset q c E).Nonempty :=
        (Fintype.piFinset_nonempty.2 hE0).image _
      have : (1 : ℝ) ≤ (sumset q c E).card := by exact_mod_cast hne.card_pos
      simpa using this
    · simp [avg]
  | k + 1, q, _, P, E, hE, β, hβ => by
    have hE' : ∀ i, (E i).Nonempty ∧ P i 0 ((E i).image (fun x => x 0)) ∧
        ∀ h ∈ (E i).image (fun x => x 0),
          HasShape (fun j => P i j.succ) (fiber (E i) h) :=
      fun i => hE i
    set H : Fin s → Finset (ZMod (q 0)) := fun i => (E i).image (fun x => x 0) with hH
    have hHne : (Fintype.piFinset H).Nonempty :=
      Fintype.piFinset_nonempty.2 fun i => (hE' i).1.image _
    have IH : ∀ h : Fin s → ZMod (q 0), ∃ Err' : (Fin s → ℤ) → ℝ,
        h ∈ Fintype.piFinset H →
          (∀ c, 1 - Err' c ≤
            ((sumset (fun j => q j.succ) c (fun i => fiber (E i) (h i))).card : ℝ) /
              ∏ j : Fin k, (q j.succ : ℝ)) ∧
          avg (Fintype.piFinset Γ) Err' ≤ ∑ j : Fin k, β j.succ := by
      intro h
      by_cases hh : h ∈ Fintype.piFinset H
      · obtain ⟨Err', h1, h2⟩ := hybrid_aux Γ k (fun j => q j.succ)
          (fun i j => P i j.succ) (fun i => fiber (E i) (h i))
          (fun i => (hE' i).2.2 (h i) (Fintype.mem_piFinset.1 hh i))
          (fun j => β j.succ) (fun j T hT => hβ j.succ T hT)
        exact ⟨Err', fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h' => absurd h' hh⟩
    choose Err' hErr' using IH
    refine ⟨fun c => tvExcess (q 0) c H + avg (Fintype.piFinset H) (fun h => Err' h c),
      fun c => ?_, ?_⟩
    · exact step_ineq q c E H hHne (fun h => Err' h c) (fun h hh => (hErr' h hh).1 c)
    · rw [avg_add, avg_comm, Fin.sum_univ_succ]
      gcongr
      · exact hβ 0 H (fun i => (hE' i).2.1)
      · exact avg_le_of_le hHne (fun h hh => (hErr' h hh).2)

end HybridAux

open HybridAux in
/-- **Hybrid argument** (Lemma 4). If, at every coordinate `j`, the average over `c ∈ ∏ Γ_i`
of the one-sided total variation excess is at most `β j` for all head sets allowed by the shapes,
then the average density of the sumset is at least `1 - ∑ j, β j`. -/
theorem hybrid {k s : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
    (P : Fin s → (j : Fin k) → Finset (ZMod (q j)) → Prop)
    (E : Fin s → Finset ((j : Fin k) → ZMod (q j))) (hE : ∀ i, HasShape (P i) (E i))
    (Γ : Fin s → Finset ℤ) (hΓ : ∀ i, (Γ i).Nonempty) (β : Fin k → ℝ)
    (hβ : ∀ j (T : Fin s → Finset (ZMod (q j))), (∀ i, P i j (T i)) →
      avg (Fintype.piFinset Γ) (fun c => tvExcess (q j) c T) ≤ β j) :
    (∏ j, (q j : ℝ)) * (1 - ∑ j, β j) ≤
      avg (Fintype.piFinset Γ) (fun c => ((sumset q c E).card : ℝ)) := by
  obtain ⟨Err, h1, h2⟩ := hybrid_aux Γ k q P E hE β hβ
  have hP : 0 < ∏ j, (q j : ℝ) :=
    prod_pos fun j _ => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hΓne : (Fintype.piFinset Γ).Nonempty := Fintype.piFinset_nonempty.2 hΓ
  calc (∏ j, (q j : ℝ)) * (1 - ∑ j, β j)
      ≤ (∏ j, (q j : ℝ)) * (1 - avg (Fintype.piFinset Γ) Err) := by gcongr
    _ = avg (Fintype.piFinset Γ) (fun c => (∏ j, (q j : ℝ)) * (1 - Err c)) :=
        (avg_one_sub_mul hΓne _ _).symm
    _ ≤ avg (Fintype.piFinset Γ) (fun c => ((sumset q c E).card : ℝ)) := by
        refine avg_le_avg fun c _ => ?_
        have := h1 c
        rw [le_div_iff₀ hP] at this
        linarith

end ShortSums
