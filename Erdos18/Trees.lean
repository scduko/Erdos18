/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Defs

/-!
# Uniform trees: the Salo–Törmä count, pruning (Lemma 5 of the paper), projections

For a nonempty finite set `A` of `k`-tuples, let `𝓑(A)` be the set of vectors `b` realized by
some subset of `A`. Salo and Törmä showed `|𝓑(A)| = |A|`. We use this to find a subset of `A`
realizing a vector `b` of large weight (`prune`). Keeping all choices at some coordinates and one
choice at the others gives a subset whose projection to the kept coordinates realizes the
restriction of `b` (`exists_proj_realizes`).
-/

@[expose] public section

open Finset

namespace ShortSums

variable {k : ℕ} {α : Fin k → Type} [∀ j, DecidableEq (α j)]

/-- A set that realizes some `b` is nonempty. -/
theorem Realizes.nonempty {b : Fin k → ℕ} {E : Finset ((j : Fin k) → α j)}
    (h : Realizes b E) : E.Nonempty := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

/-- If `E` realizes `b`, then `1 ≤ b j` at every coordinate. -/
theorem Realizes.one_le {b : Fin k → ℕ} {E : Finset ((j : Fin k) → α j)}
    (h : Realizes b E) (j : Fin k) : 1 ≤ b j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    obtain ⟨hne, hcard, hfib⟩ := h
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [← hcard]; exact Finset.card_pos.mpr (hne.image _)
    · obtain ⟨h0, hh0⟩ := hne.image (fun x => x 0)
      exact ih (hfib h0 hh0) j

/-- The values of the coordinates of a realizing set are bounded by the size of the alphabet. -/
theorem Realizes.le_card_image {b : Fin k → ℕ} {E : Finset ((j : Fin k) → α j)}
    (h : Realizes b E) (j : Fin k) : b j ≤ (E.image (fun x => x j)).card := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    obtain ⟨hne, hcard, hfib⟩ := h
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hcard.symm.le
    · obtain ⟨h0, hh0⟩ := hne.image (fun x => x 0)
      refine (ih (hfib h0 hh0) j).trans (card_le_card ?_)
      intro y hy
      simp only [fiber, mem_image, mem_filter] at hy ⊢
      obtain ⟨z, ⟨⟨x, ⟨hx, _⟩, rfl⟩, rfl⟩⟩ := hy
      exact ⟨x, hx, rfl⟩

/-- A set realizing `b` has the shape "the `j`-th head sets have `b j` elements". -/
theorem Realizes.hasShape {b : Fin k → ℕ} {E : Finset ((j : Fin k) → α j)} (h : Realizes b E) :
    HasShape (fun j T => T.card = b j) E := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨hne, hcard, hfib⟩ := h
    exact ⟨hne, hcard, fun h hh => ih (hfib h hh)⟩

/-- A set built from a head set `S` and fibres `G h` realizing `Fin.tail c` realizes `c`. -/
theorem realizes_biUnion_cons {r : ℕ} {β : Fin (r + 1) → Type} [∀ j, DecidableEq (β j)]
    {c : Fin (r + 1) → ℕ} (S : Finset (β 0)) (G : β 0 → Finset ((i : Fin r) → β i.succ))
    (hS : S.Nonempty) (hcard : S.card = c 0) (hG : ∀ h ∈ S, Realizes (Fin.tail c) (G h)) :
    Realizes c
      (S.biUnion (fun h => (G h).image (fun y => (Fin.cons h y : (i : Fin (r + 1)) → β i)))) := by
  set F := S.biUnion (fun h => (G h).image (fun y => (Fin.cons h y : (i : Fin (r + 1)) → β i)))
    with hF
  have himg : F.image (fun x => x 0) = S := by
    ext h
    simp only [hF, mem_image, mem_biUnion]
    constructor
    · rintro ⟨x, ⟨h', hh', y, _, rfl⟩, rfl⟩
      simpa using hh'
    · intro hh
      obtain ⟨y, hy⟩ := (hG h hh).nonempty
      exact ⟨Fin.cons h y, ⟨h, hh, y, hy, rfl⟩, by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← himg] at hS
    exact hS.of_image
  · rw [himg, hcard]
  · intro h hh
    rw [himg] at hh
    have hfib : fiber F h = G h := by
      ext y
      simp only [fiber, hF, mem_image, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨x, ⟨⟨h', hh', y', hy', rfl⟩, hx0⟩, rfl⟩
        simp only [Fin.cons_zero] at hx0
        subst hx0
        simpa using hy'
      · intro hy
        exact ⟨Fin.cons h y, ⟨⟨h, hh, y, hy, rfl⟩, by simp⟩, by simp⟩
    rw [hfib]
    exact hG h hh

/-! ### The Salo–Törmä count -/

/-- The fibre of `A` above `h` has as many elements as the part of `A` with first coordinate `h`
(the map `Fin.tail` is injective there). -/
theorem card_fiber_eq_card_filter {k : ℕ} {α : Fin (k + 1) → Type} [∀ j, DecidableEq (α j)]
    (A : Finset ((j : Fin (k + 1)) → α j)) (h : α 0) :
    (fiber A h).card = (A.filter (fun x => x 0 = h)).card := by
  unfold fiber
  refine card_image_of_injOn ?_
  intro x hx y hy hxy
  simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hx.2, hy.2]
  exact congrArg _ hxy

/-- **Salo–Törmä count** (the inequality `|A| ≤ |𝓑(A)|`). There is a family `B` of at least `|A|`
vectors, each realized by some subset of `A`.

The family is built recursively on the first coordinate: if `B_h` is the family for the fibre
`A_h`, then `B` consists of the vectors `(b₀, b')` with `1 ≤ b₀ ≤ #{h : b' ∈ B_h}`, so that
`|B| = ∑_{b'} #{h : b' ∈ B_h} = ∑_h |B_h| ≥ ∑_h |A_h| = |A|`. -/
theorem exists_realizing_family (A : Finset ((j : Fin k) → α j)) :
    ∃ B : Finset (Fin k → ℕ), A.card ≤ B.card ∧ ∀ b ∈ B, ∃ E ⊆ A, Realizes b E := by
  induction k with
  | zero =>
    by_cases hA : A.Nonempty
    · refine ⟨{fun _ => 0}, ?_, ?_⟩
      · rw [Finset.card_singleton]; exact Finset.card_le_one_of_subsingleton A
      · intro b _; exact ⟨A, subset_rfl, hA⟩
    · refine ⟨∅, ?_, by simp⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp
  | succ k ih =>
    set H := A.image (fun x => x 0) with hH
    have key : ∀ h : α 0, ∃ B : Finset (Fin k → ℕ), (fiber A h).card ≤ B.card ∧
        ∀ b ∈ B, ∃ E ⊆ fiber A h, Realizes b E := fun h => ih (fiber A h)
    choose B hBcard hBreal using key
    set n : (Fin k → ℕ) → ℕ := fun b' => (H.filter (fun h => b' ∈ B h)).card with hn
    set T := H.biUnion B with hT
    refine ⟨T.biUnion (fun b' => (Icc 1 (n b')).image
      (fun b0 => (Fin.cons b0 b' : Fin (k + 1) → ℕ))), ?_, ?_⟩
    · -- counting
      rw [Finset.card_biUnion]
      · simp_rw [Finset.card_image_of_injective _ (Fin.cons_left_injective _), Nat.card_Icc,
          Nat.add_sub_cancel]
        have h1 : ∑ b' ∈ T, n b' = ∑ h ∈ H, (B h).card := by
          have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := H) (t := T)
            (r := fun h b' => b' ∈ B h)
          rw [show (∑ b' ∈ T, n b') = _ from this.symm]
          refine sum_congr rfl (fun h hh => ?_)
          unfold bipartiteAbove
          congr 1
          ext b'
          simp only [mem_filter, and_iff_right_iff_imp]
          intro hb'
          exact mem_biUnion.2 ⟨h, hh, hb'⟩
        have h2 : A.card = ∑ h ∈ H, (fiber A h).card := by
          rw [card_eq_sum_card_fiberwise (f := fun x => x 0) (t := H)
            (fun x hx => mem_image_of_mem _ hx)]
          exact sum_congr rfl (fun h _ => (card_fiber_eq_card_filter A h).symm)
        rw [h1, h2]
        exact Finset.sum_le_sum (fun h _ => hBcard h)
      · intro b₁ _ b₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [mem_image] at hx₁ hx₂
        obtain ⟨c₁, _, rfl⟩ := hx₁
        obtain ⟨c₂, _, hc⟩ := hx₂
        exact hne (Fin.cons_injective2 hc).2.symm
    · -- realization: choose `b₀` heads and realize `b'` in each of their fibres
      intro b hb
      simp only [mem_biUnion, mem_image, mem_Icc] at hb
      obtain ⟨b', hb'T, b0, ⟨hb0, hb0n⟩, rfl⟩ := hb
      obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hb0n
      have hS : ∀ h ∈ S, ∃ E ⊆ fiber A h, Realizes b' E := fun h hS =>
        hBreal h b' (mem_filter.1 (hSsub hS)).2
      choose! E hEsub hEreal using hS
      refine ⟨S.biUnion fun h => (E h).image fun y => (Fin.cons h y : (j : Fin (k + 1)) → α j),
        ?_, realizes_biUnion_cons S E (card_pos.1 (by omega)) (by rw [hScard]; simp)
          fun h hh => by rw [Fin.tail_cons]; exact hEreal h hh⟩
      intro x hx
      simp only [mem_biUnion, mem_image] at hx
      obtain ⟨h, hh, y, hy, rfl⟩ := hx
      have := hEsub h hh hy
      simp only [fiber, mem_image, mem_filter] at this
      obtain ⟨z, ⟨hz, rfl⟩, rfl⟩ := this
      simpa using hz

/-! ### The weighted sum `∑_{m=1}^n wt(m)⁻²` -/

namespace TreesAux

/-- Every weight `wt K m` is at least `1`. -/
theorem one_le_wt (K m : ℕ) : 1 ≤ wt K m := le_max_left _ _

/-- `wt(m)⁻² ≤ 1`. -/
theorem wt_inv_sq_le_one (K m : ℕ) : (wt K m ^ 2)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_wt K m))

/-- `wt(m)⁻² ≤ K²/m²` for `K, m ≥ 1`. -/
theorem wt_inv_sq_le (K m : ℕ) (hK : 1 ≤ K) (hm : 1 ≤ m) :
    (wt K m ^ 2)⁻¹ ≤ (K : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m : ℝ) / K ≤ wt K m := le_max_right _ _
  have h2 : ((m : ℝ) / K) ^ 2 ≤ wt K m ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  calc (wt K m ^ 2)⁻¹ ≤ (((m : ℝ) / K) ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    _ = (K : ℝ) ^ 2 / (m : ℝ) ^ 2 := by field_simp

/-- `∑_{m=1}^{n} wt(m)⁻² ≤ n`. -/
theorem sum_wt_inv_sq_le_card (K n : ℕ) : ∑ m ∈ Icc 1 n, (wt K m ^ 2)⁻¹ ≤ n := by
  calc ∑ m ∈ Icc 1 n, (wt K m ^ 2)⁻¹ ≤ (Icc 1 n).card • (1 : ℝ) :=
        sum_le_card_nsmul _ _ _ (fun m _ => wt_inv_sq_le_one K m)
    _ = n := by simp

/-- `∑_{m=1}^{n} wt(m)⁻² ≤ 2K - K²/n` for `1 ≤ K ≤ n`. -/
theorem sum_wt_inv_sq_le_of_le (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (hn : K ≤ n) :
    ∑ m ∈ Icc 1 n, (wt K m ^ 2)⁻¹ ≤ 2 * K - (K : ℝ) ^ 2 / n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    calc ∑ m ∈ Icc 1 K, (wt K m ^ 2)⁻¹ ≤ K := sum_wt_inv_sq_le_card K K
      _ = 2 * K - (K : ℝ) ^ 2 / K := by field_simp; ring
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hn' : (K : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hK' hn'
    have h3 := wt_inv_sq_le K (n + 1) hK (by omega)
    push_cast at h3 ⊢
    have key : (K : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ (K : ℝ) ^ 2 / n - (K : ℝ) ^ 2 / (n + 1) := by
      rw [div_sub_div _ _ hn0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (K : ℝ), mul_pos hn0 hn0]
    linarith

end TreesAux

open TreesAux in
/-- `∑_{m=1}^{n} wt(m)⁻² ≤ 1` if `n ≤ 1`, and `≤ 2K` in general (using `wt(m)⁻² = min(1, K²/m²)`
and `∑_{m>K} K²/m² ≤ K`). -/
theorem sum_wt_inv_sq_le (K : ℕ) (hK : 1 ≤ K) (n : ℕ) :
    ∑ m ∈ Icc 1 n, (wt K m ^ 2)⁻¹ ≤ if n ≤ 1 then (1 : ℝ) else 2 * K := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  split_ifs with hn
  · exact (sum_wt_inv_sq_le_card K n).trans (by exact_mod_cast hn)
  · rcases le_total n K with h | h
    · exact (sum_wt_inv_sq_le_card K n).trans (by
        have : (n : ℝ) ≤ K := by exact_mod_cast h
        linarith)
    · refine (sum_wt_inv_sq_le_of_le K hK n h).trans ?_
      have : (0 : ℝ) ≤ (K : ℝ) ^ 2 / n := by positivity
      linarith

/-! ### Pruning -/

open TreesAux in
/-- **Pruning.** Every nonempty finite set `A` of tuples contains a subset realizing a vector
`b` whose weight is large. Coordinates on which `A` is constant cost nothing. -/
theorem prune (K : ℕ) (hK : 1 ≤ K) (A : Finset ((j : Fin k) → α j)) (hA : A.Nonempty) :
    ∃ E ⊆ A, ∃ b : Fin k → ℕ, Realizes b E ∧
      (∀ j, 1 ≤ b j ∧ b j ≤ (A.image (fun x => x j)).card) ∧
      (A.card : ℝ) ≤ (∏ j, (if (A.image (fun x => x j)).card ≤ 1 then (1 : ℝ) else 2 * K)) *
        ∏ j, wt K (b j) ^ 2 := by
  obtain ⟨B, hAB, hB⟩ := exists_realizing_family A
  have hbounds : ∀ b ∈ B, ∀ j, 1 ≤ b j ∧ b j ≤ (A.image (fun x => x j)).card := by
    intro b hb j
    obtain ⟨E, hEA, hE⟩ := hB b hb
    exact ⟨hE.one_le j, (hE.le_card_image j).trans (card_le_card (image_subset_image hEA))⟩
  have hBne : B.Nonempty := card_pos.1 (lt_of_lt_of_le (card_pos.2 hA) hAB)
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image (fun b => ∏ j, (wt K (b j) ^ 2)⁻¹) hBne
  have hsum : ∑ b ∈ B, ∏ j, (wt K (b j) ^ 2)⁻¹ ≤
      ∏ j, (if (A.image (fun x => x j)).card ≤ 1 then (1 : ℝ) else 2 * K) := by
    calc ∑ b ∈ B, ∏ j, (wt K (b j) ^ 2)⁻¹
        ≤ ∑ b ∈ Fintype.piFinset (fun j => Icc 1 (A.image (fun x => x j)).card),
            ∏ j, (wt K (b j) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro b hb
          rw [Fintype.mem_piFinset]
          intro j
          exact mem_Icc.2 (hbounds b hb j)
      _ = ∏ j, ∑ m ∈ Icc 1 (A.image (fun x => x j)).card, (wt K m ^ 2)⁻¹ :=
          (prod_univ_sum (fun j => Icc 1 (A.image (fun x => x j)).card)
            (fun _ m => (wt K m ^ 2)⁻¹)).symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => by positivity))
          (fun j _ => sum_wt_inv_sq_le K hK _)
  have hcardle : (B.card : ℝ) * ∏ j, (wt K (b j) ^ 2)⁻¹ ≤ ∑ b ∈ B, ∏ j, (wt K (b j) ^ 2)⁻¹ := by
    rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ hmin
  obtain ⟨E, hEA, hE⟩ := hB b hb
  refine ⟨E, hEA, b, hE, hbounds b hb, ?_⟩
  have hpos : 0 < ∏ j, wt K (b j) ^ 2 :=
    prod_pos (fun j _ => pow_pos (lt_of_lt_of_le one_pos (one_le_wt K (b j))) 2)
  have hinv : ∏ j, (wt K (b j) ^ 2)⁻¹ = (∏ j, wt K (b j) ^ 2)⁻¹ := prod_inv_distrib _
  calc (A.card : ℝ) ≤ B.card := by exact_mod_cast hAB
    _ = B.card * (∏ j, (wt K (b j) ^ 2)⁻¹) * ∏ j, wt K (b j) ^ 2 := by
        rw [hinv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcardle.trans hsum) hpos.le

/-! ### Projections -/

/-- **Projection.** Keeping all choices at the coordinates `e 0 < e 1 < ⋯` and one choice at every
other coordinate (after each prefix), we obtain `E' ⊆ E` whose projection to the coordinates
`e i` realizes the restriction of `b`. -/
theorem exists_proj_realizes {k : ℕ} {α : Fin k → Type} [∀ j, DecidableEq (α j)]
    {b : Fin k → ℕ} {E : Finset ((j : Fin k) → α j)} (hE : Realizes b E)
    {r : ℕ} (e : Fin r → Fin k) (he : StrictMono e) :
    ∃ E' ⊆ E,
      Realizes (fun i => b (e i)) (E'.image (fun x : (j : Fin k) → α j => fun i => x (e i))) := by
  induction k generalizing r with
  | zero =>
    cases r with
    | succ r => exact (e 0).elim0
    | zero =>
      obtain ⟨x, hx⟩ := hE.nonempty
      exact ⟨{x}, singleton_subset_iff.2 hx, (singleton_nonempty x).image _⟩
  | succ k ih =>
    obtain ⟨hne, hcard, hfib⟩ := hE
    by_cases hz : ∀ i, e i ≠ 0
    · -- case (b): coordinate `0` is not kept
      obtain ⟨e', he', rfl⟩ : ∃ e' : Fin r → Fin k, StrictMono e' ∧ e = fun i => (e' i).succ :=
        ⟨fun i => (e i).pred (hz i), fun i j hij => Fin.pred_lt_pred_iff.2 (he hij),
          funext fun i => (Fin.succ_pred _ _).symm⟩
      obtain ⟨h₀, hh₀⟩ := hne.image (fun x => x 0)
      obtain ⟨F, hFsub, hFreal⟩ := ih (hfib h₀ hh₀) e' he'
      refine ⟨F.image (Fin.cons h₀), ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        have := hFsub hy
        simp only [fiber, mem_image, mem_filter] at this
        obtain ⟨z, ⟨hz, hz0⟩, rfl⟩ := this
        subst hz0
        simpa using hz
      · rw [image_image]
        exact hFreal
    · -- case (a): coordinate `0` is kept
      simp only [not_forall, not_not] at hz
      obtain ⟨i₀, hi₀⟩ := hz
      cases r with
      | zero => exact i₀.elim0
      | succ r =>
      have h0 : e 0 = 0 := le_antisymm (hi₀ ▸ he.monotone (Fin.zero_le _)) (Fin.zero_le _)
      have hne' : ∀ i : Fin r, e i.succ ≠ 0 := fun i => (h0 ▸ he (Fin.succ_pos i)).ne'
      obtain ⟨e', he', rfl⟩ : ∃ e' : Fin r → Fin k, StrictMono e' ∧
          e = Fin.cons 0 (fun i => (e' i).succ) :=
        ⟨fun i => (e i.succ).pred (hne' i),
          fun i j hij => Fin.pred_lt_pred_iff.2 (he (Fin.succ_lt_succ_iff.2 hij)),
          funext fun i => by
            refine Fin.cases ?_ (fun i => ?_) i
            · exact h0
            · exact (Fin.succ_pred (e i.succ) (hne' i)).symm⟩
      set H := E.image (fun x => x 0) with hH
      have key : ∀ h ∈ H, ∃ F ⊆ fiber E h, Realizes (fun i => Fin.tail b (e' i))
          (F.image (fun y : (j : Fin k) → α j.succ => fun i => y (e' i))) :=
        fun h hh => ih (hfib h hh) e' he'
      choose! F hFsub hFreal using key
      refine ⟨H.biUnion (fun h => (F h).image (Fin.cons h)), ?_, ?_⟩
      · intro x hx
        obtain ⟨h, hh, hx⟩ := mem_biUnion.1 hx
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        have := hFsub h hh hy
        simp only [fiber, mem_image, mem_filter] at this
        obtain ⟨z, ⟨hz, hz0⟩, rfl⟩ := this
        subst hz0
        simpa using hz
      · have heq : (H.biUnion (fun h => (F h).image (Fin.cons h))).image
            (fun x : (j : Fin (k + 1)) → α j =>
              fun i => x ((Fin.cons 0 (fun i => (e' i).succ) : Fin (r + 1) → Fin (k + 1)) i)) =
            H.biUnion (fun h => ((F h).image
              (fun y : (j : Fin k) → α j.succ => fun i => y (e' i))).image
              (fun z => (Fin.cons h z : (i : Fin (r + 1)) →
                α ((Fin.cons 0 (fun i => (e' i).succ) : Fin (r + 1) → Fin (k + 1)) i)))) := by
          rw [biUnion_image]
          refine biUnion_congr rfl (fun h _ => ?_)
          rw [image_image]
          refine (image_congr (fun y _ => ?_)).trans image_image.symm
          funext i
          refine Fin.cases ?_ (fun i => ?_) i <;> rfl
        rw [heq]
        exact realizes_biUnion_cons
          (β := fun i => α ((Fin.cons 0 (fun i => (e' i).succ) : Fin (r + 1) → Fin (k + 1)) i))
          (c := fun i => b ((Fin.cons 0 (fun i => (e' i).succ) : Fin (r + 1) → Fin (k + 1)) i))
          H (fun h => (F h).image (fun y : (j : Fin k) → α j.succ => fun i => y (e' i)))
          (hne.image _) hcard (fun h hh => hFreal h hh)

end ShortSums
