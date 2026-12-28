/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Blocks
public import Erdos18.Trees

/-!
# Lemma 11: digits modulo prime powers

From a set `S` of `≥ B^{1-δ/20}` residues modulo `B`, we extract `U M ∣ B` with `log M ≥ (log B)/4`
and `S' ⊆ S` in one class `a₀` modulo `U` such that `E = {(s - a₀)/U mod M}`, written in prime-power
coordinates (increasing primes), has the shape `SpreadAt δ` at each block: after any choice of the
earlier blocks, each class modulo `p^j` holds at most a fraction `p^{-(1-δ)j}` of the choices.

Proof (paper, Lemma 11): process the primes of `B` in decreasing order on base-`p` digit
vectors; with `X_b = {x : b ∈ 𝓑(A_x)}` and the Salo–Törmä count `∑_b |X_b| ≥ |A|`
(`exists_realizing_family` in `Erdos18/Trees.lean`) choose `b` maximizing `|X_b| ∏ b_i` (harmonic
sum `≤ 1 + log p ≤ p^{δ/8}`), then fix the first `u` digits (`u` minimizing `∏_{i≤u} b_i/p^{1-δ}`)
if `u ≤ ℓ/2`, or discard `p`; discarded prime powers have total log `≤ (7/20) log B`. Then rebuild
`S'` in increasing order.

Formalization: residues are natural numbers, and a digit tree at `p` is recorded only through the
fibre counts `TrimAux.Tree` (each class modulo `p^m` holds `|F| / ∏_{i<m} b_i` elements), obtained
from `Realizes` on base-`p` digit vectors. `TrimAux.step` is the step at the largest prime;
`TrimAux.claim` runs both passes at once by induction on the set of primes (largest first, the
recursive call handling the smaller primes), keeping the fibre bound `TrimAux.Spr` on residues
modulo `q^{ℓ_q}`, which does not depend on `U` or `a₀`. The blocks, `U` and `a₀` are built only at
the end, and `TrimAux.hasShape_image` turns the fibre bounds into `HasShape`.
-/

@[expose] public section

open Finset

namespace ShortSums.TrimAux

theorem realizes_card {k : ℕ} {α : Fin k → Type} [∀ j, DecidableEq (α j)] {b : Fin k → ℕ}
    {E : Finset ((j : Fin k) → α j)} (h : Realizes b E) : E.card = ∏ i, b i := by
  induction k with
  | zero =>
    have h1 : E.card ≤ 1 := Finset.card_le_one.2 (fun a _ b _ => Subsingleton.elim a b)
    have h2 : 0 < E.card := card_pos.2 h
    simp only [Finset.univ_eq_empty, prod_empty]
    omega
  | succ k ih =>
    obtain ⟨hne, hcard, hfib⟩ := h
    rw [card_eq_sum_card_image (fun x => x 0) E, Fin.prod_univ_succ, ← hcard,
      ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun h hh => ?_)
    rw [← card_fiber_eq_card_filter, ih (hfib h hh)]
    rfl

theorem card_filter_agree_succ {k : ℕ} {α : Fin (k + 1) → Type} [∀ j, DecidableEq (α j)]
    (E : Finset ((j : Fin (k + 1)) → α j)) (x : (j : Fin (k + 1)) → α j) (m : ℕ) :
    (E.filter (fun y => ∀ i : Fin (k + 1), (i : ℕ) < m + 1 → y i = x i)).card =
      ((fiber E (x 0)).filter
        (fun y => ∀ i : Fin k, (i : ℕ) < m → y i = x i.succ)).card := by
  unfold fiber
  rw [filter_image, card_image_of_injOn, filter_filter]
  · congr 1
    refine filter_congr (fun y _ => ?_)
    rw [Fin.forall_fin_succ]
    simp only [Fin.val_zero, Fin.val_succ, Fin.tail]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0 (by omega), fun i hi => h1 i (by omega)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun _ => h0, fun i hi => h1 i (by omega)⟩
  · intro y hy z hz hyz
    rw [mem_coe, mem_filter, mem_filter] at hy hz
    rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail z, hy.1.2, hz.1.2]
    exact congrArg _ hyz

theorem realizes_card_agree {k : ℕ} {α : Fin k → Type} [∀ j, DecidableEq (α j)]
    {b : Fin k → ℕ} {E : Finset ((j : Fin k) → α j)} (h : Realizes b E) (β : ℕ → ℕ)
    (hβ : ∀ i : Fin k, b i = β i) (m : ℕ) (hm : m ≤ k) (x : (j : Fin k) → α j) (hx : x ∈ E) :
    (E.filter (fun y => ∀ i : Fin k, (i : ℕ) < m → y i = x i)).card * ∏ i ∈ range m, β i =
      E.card := by
  induction k generalizing m β with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp
  | succ k ih =>
    rcases m with _ | m
    · simp
    have hE := h
    obtain ⟨hne, hcard, hfib⟩ := h
    have hx0 : x 0 ∈ E.image (fun x => x 0) := mem_image_of_mem _ hx
    have hxt : Fin.tail x ∈ fiber E (x 0) := by
      unfold fiber
      exact mem_image.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩, rfl⟩
    have : ((fiber E (x 0)).filter
        (fun y => ∀ i : Fin k, (i : ℕ) < m → y i = x i.succ)).card *
        ∏ i ∈ range m, β (i + 1) = (fiber E (x 0)).card :=
      ih (hfib (x 0) hx0) (fun i => β (i + 1)) (fun i => hβ i.succ) m (by omega)
        (Fin.tail x) hxt
    have h2 : (fiber E (x 0)).card = ∏ i, Fin.tail b i := realizes_card (hfib (x 0) hx0)
    have h3 : E.card = β 0 * ∏ i, Fin.tail b i := by
      rw [realizes_card hE, Fin.prod_univ_succ, hβ 0]; rfl
    rw [card_filter_agree_succ, prod_range_succ', h3, ← h2, ← this]
    ring

theorem digit_eq_of_mod_eq {p y z m i : ℕ} (h : y % p ^ m = z % p ^ m) (hi : i < m) :
    y / p ^ i % p = z / p ^ i % p := by
  have hd : p ^ i * p ∣ p ^ m := by
    rw [← pow_succ]; exact pow_dvd_pow p hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self z,
    ← Nat.mod_mod_of_dvd y hd, ← Nat.mod_mod_of_dvd z hd, h]

theorem digits_agree_iff (p y z m : ℕ) :
    (∀ i < m, y / p ^ i % p = z / p ^ i % p) ↔ y % p ^ m = z % p ^ m := by
  refine ⟨fun h => ?_, fun h i hi => digit_eq_of_mod_eq h hi⟩
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := z), ih (fun i hi => h i (by omega)),
      h m (by omega)]

theorem forall_lt_succ_iff {k : ℕ} (i : Fin k) (φ : Fin (k + 1) → Prop) :
    (∀ i' : Fin (k + 1), i' < i.succ → φ i') ↔ φ 0 ∧ ∀ i' : Fin k, i' < i → φ i'.succ := by
  rw [Fin.forall_fin_succ]
  simp only [Fin.succ_pos, true_implies, Fin.succ_lt_succ_iff]

theorem hasShape_image {ι : Type*} {k : ℕ} {α : Fin k → Type} [∀ j, DecidableEq (α j)]
    (P : (j : Fin k) → Finset (α j) → Prop) (S : Finset ι) (G : ι → (j : Fin k) → α j)
    (hS : S.Nonempty)
    (hP : ∀ i : Fin k, ∀ s ∈ S, P i ((S.filter
      (fun s' => ∀ i' : Fin k, i' < i → G s' i' = G s i')).image (fun s' => G s' i))) :
    HasShape P (S.image G) := by
  classical
  induction k generalizing S with
  | zero => exact hS.image G
  | succ k ih =>
    refine ⟨hS.image G, ?_, ?_⟩
    · obtain ⟨s₀, hs₀⟩ := hS
      have := hP 0 s₀ hs₀
      rw [filter_true_of_mem (fun s' _ i' hi' => absurd hi' (Fin.not_lt_zero i'))] at this
      rw [image_image]
      exact this
    · intro h hh
      have hfib : fiber (S.image G) h =
          (S.filter (fun s => G s 0 = h)).image (fun s => Fin.tail (G s)) := by
        unfold fiber
        rw [filter_image, image_image]
        rfl
      rw [hfib]
      refine ih (fun j => P j.succ) _ (fun s => Fin.tail (G s)) ?_ ?_
      · obtain ⟨g, hg, rfl⟩ := mem_image.1 hh
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hg
        exact ⟨s, mem_filter.2 ⟨hs, rfl⟩⟩
      · intro i s hs
        rw [mem_filter] at hs
        have := hP i.succ s hs.1
        have hset : (S.filter (fun s => G s 0 = h)).filter
            (fun s' => ∀ i' < i, Fin.tail (G s') i' = Fin.tail (G s) i') =
            S.filter (fun s' => ∀ i' < i.succ, G s' i' = G s i') := by
          rw [filter_filter]
          refine filter_congr (fun s' _ => ?_)
          rw [forall_lt_succ_iff i (fun i' => G s' i' = G s i'), hs.2]
          rfl
        rw [hset]
        exact this

theorem card_image_eq_of_iff {ι β γ : Type*} [DecidableEq β] [DecidableEq γ] {W : Finset ι}
    {f : ι → β} {g : ι → γ} (h : ∀ a ∈ W, ∀ b ∈ W, f a = f b ↔ g a = g b) :
    (W.image f).card = (W.image g).card := by
  classical
  set I := W.image (fun a => (f a, g a))
  have h1 : W.image f = I.image Prod.fst := by rw [image_image]; rfl
  have h2 : W.image g = I.image Prod.snd := by rw [image_image]; rfl
  have i1 : Set.InjOn Prod.fst (I : Set (β × γ)) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    simp only at hxy
    rw [(h a ha b hb).1 hxy, hxy]
  have i2 : Set.InjOn Prod.snd (I : Set (β × γ)) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    simp only at hxy
    rw [(h a ha b hb).2 hxy, hxy]
  rw [h1, h2, card_image_of_injOn i1, card_image_of_injOn i2]

theorem redPow_intCast {p k j : ℕ} (hp : 0 < p) (hj : j ≤ k) (z : ℤ) :
    redPow p k j (z : ZMod (p ^ k)) = (z : ZMod (p ^ j)) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp k).ne'⟩
  have h : ∀ x : ZMod (p ^ k), redPow p k j x = ZMod.castHom (pow_dvd_pow p hj) _ x := by
    intro x
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rfl
  rw [h, map_intCast]

theorem dvd_div_sub_iff {q u j U V : ℕ} (hq : q ≠ 0) (hU : U = q ^ u * V)
    (hV : Nat.Coprime V q) {a₀ s s' : ℤ} (hs : (U : ℤ) ∣ s - a₀) (hs' : (U : ℤ) ∣ s' - a₀) :
    (q : ℤ) ^ j ∣ (s' - a₀) / U - (s - a₀) / U ↔ (q : ℤ) ^ (u + j) ∣ s' - s := by
  have e1 := Int.mul_ediv_cancel' hs
  have e2 := Int.mul_ediv_cancel' hs'
  set z := (s - a₀) / U
  set z' := (s' - a₀) / U
  have hss : s' - s = (q : ℤ) ^ u * ((V : ℤ) * (z' - z)) := by
    have : ((U : ℕ) : ℤ) = (q : ℤ) ^ u * V := by rw [hU]; push_cast; ring
    rw [this] at e1 e2
    linear_combination e1 - e2
  rw [hss, pow_add]
  constructor
  · intro h
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h _)
  · intro h
    have hq' : (q : ℤ) ^ u ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq)
    have h2 := (mul_dvd_mul_iff_left hq').1 h
    have hcop : IsCoprime ((q : ℤ) ^ j) (V : ℤ) := by
      have : Nat.Coprime (q ^ j) V := Nat.Coprime.pow_left j hV.symm
      have := Nat.isCoprime_iff_coprime.2 this
      push_cast at this
      exact this
    exact hcop.dvd_of_dvd_mul_left h2

theorem intCast_div_eq_iff {q u j U V : ℕ} (hq : q ≠ 0) (hU : U = q ^ u * V)
    (hV : Nat.Coprime V q) {a₀ : ℤ} {s s' : ℕ} (hs : (U : ℤ) ∣ (s : ℤ) - a₀)
    (hs' : (U : ℤ) ∣ (s' : ℤ) - a₀) :
    ((((s : ℤ) - a₀) / (U : ℤ) : ℤ) : ZMod (q ^ j)) =
      ((((s' : ℤ) - a₀) / (U : ℤ) : ℤ) : ZMod (q ^ j)) ↔ s ≡ s' [MOD q ^ (u + j)] := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.modEq_iff_dvd]
  push_cast
  exact dvd_div_sub_iff hq hU hV hs hs'

/-- Fibre bound on a set of residues modulo `q ^ ℓ`, after `u` fixed digits. -/
def Spr (δ : ℝ) (q u ℓ : ℕ) (V : Finset ℕ) : Prop :=
  ∀ j ∈ Icc 1 (ℓ - u), ∀ c : ℕ,
    ((V.filter (fun v => v ≡ c [MOD q ^ (u + j)])).card : ℝ) ≤
      (q : ℝ) ^ (-(1 - δ) * (j : ℝ)) * V.card

theorem spreadAt_of_spr {δ : ℝ} {q u ℓ U V : ℕ} (hq : q.Prime) (hul : u ≤ ℓ)
    (hU : U = q ^ u * V) (hV : Nat.Coprime V q) {a₀ : ℤ} {W : Finset ℕ}
    (hW : ∀ s ∈ W, (U : ℤ) ∣ (s : ℤ) - a₀) (hspr : Spr δ q u ℓ (W.image (· % q ^ ℓ))) :
    SpreadAt δ q (ℓ - u) (W.image (fun s : ℕ => ((((s : ℤ) - a₀) / (U : ℤ) : ℤ) :
      ZMod (q ^ (ℓ - u))))) := by
  have key : ∀ s ∈ W, ∀ s' ∈ W, ∀ j, ((((s : ℤ) - a₀) / (U : ℤ) : ℤ) : ZMod (q ^ j)) =
      ((((s' : ℤ) - a₀) / (U : ℤ) : ℤ) : ZMod (q ^ j)) ↔ s ≡ s' [MOD q ^ (u + j)] :=
    fun s hs s' hs' j => intCast_div_eq_iff hq.ne_zero hU hV (hW s hs) (hW s' hs')
  intro j hj v
  rw [mem_Icc] at hj
  have hcard : (W.image (fun s : ℕ => ((((s : ℤ) - a₀) / (U : ℤ) : ℤ) :
      ZMod (q ^ (ℓ - u))))).card = (W.image (· % q ^ ℓ)).card := by
    refine card_image_eq_of_iff (fun s hs s' hs' => ?_)
    rw [key s hs s' hs', Nat.add_sub_cancel' hul]
    rfl
  rw [hcard, filter_image]
  by_cases hne : (W.filter (fun s : ℕ => redPow q (ℓ - u) j ((((s : ℤ) - a₀) / (U : ℤ) : ℤ) :
      ZMod (q ^ (ℓ - u))) = v)).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    rw [mem_filter] at hs₀
    have hset : W.filter (fun s : ℕ => redPow q (ℓ - u) j ((((s : ℤ) - a₀) / (U : ℤ) : ℤ) :
        ZMod (q ^ (ℓ - u))) = v) = W.filter (fun s => s ≡ s₀ [MOD q ^ (u + j)]) := by
      refine filter_congr (fun s hs => ?_)
      rw [← hs₀.2, redPow_intCast hq.pos hj.2, redPow_intCast hq.pos hj.2, key s hs s₀ hs₀.1]
    rw [hset]
    have hcard2 : ((W.filter (fun s => s ≡ s₀ [MOD q ^ (u + j)])).image
        (fun s : ℕ => ((((s : ℤ) - a₀) / (U : ℤ) : ℤ) : ZMod (q ^ (ℓ - u))))).card =
        ((W.image (· % q ^ ℓ)).filter (fun v => v ≡ s₀ [MOD q ^ (u + j)])).card := by
      rw [filter_image]
      have hfe : W.filter (fun s => s % q ^ ℓ ≡ s₀ [MOD q ^ (u + j)]) =
          W.filter (fun s => s ≡ s₀ [MOD q ^ (u + j)]) := by
        refine filter_congr (fun s _ => ?_)
        have hd : q ^ (u + j) ∣ q ^ ℓ := pow_dvd_pow q (by omega)
        unfold Nat.ModEq
        rw [Nat.mod_mod_of_dvd _ hd]
      rw [hfe]
      refine card_image_eq_of_iff (fun s hs s' hs' => ?_)
      rw [key s (mem_filter.1 hs).1 s' (mem_filter.1 hs').1, Nat.add_sub_cancel' hul]
      rfl
    rw [hcard2]
    exact hspr j (mem_Icc.2 ⟨hj.1, by omega⟩) s₀
  · rw [not_nonempty_iff_eq_empty.1 hne, image_empty, card_empty, Nat.cast_zero]
    positivity

/-! ### Digit trees at one prime -/

/-- Base-`p` digits. -/
def digs (p ℓ y : ℕ) : Fin ℓ → ℕ := fun i => y / p ^ (i : ℕ) % p

/-- `F` is a digit tree with branching numbers `β`: each class modulo `p ^ m` occurring in `F`
holds `|F| / ∏_{i < m} β i` elements. -/
def Tree (p ℓ : ℕ) (β : ℕ → ℕ) (F : Finset ℕ) : Prop :=
  ∀ m ≤ ℓ, ∀ y₀ ∈ F, (F.filter (fun y => y ≡ y₀ [MOD p ^ m])).card * ∏ i ∈ range m, β i = F.card

theorem agree_digs_iff {p ℓ m y z : ℕ} (hm : m ≤ ℓ) :
    (∀ i : Fin ℓ, (i : ℕ) < m → digs p ℓ y i = digs p ℓ z i) ↔ y ≡ z [MOD p ^ m] := by
  rw [Nat.ModEq, ← digits_agree_iff]
  constructor
  · intro h i hi
    exact h ⟨i, by omega⟩ hi
  · intro h i hi
    exact h i hi

theorem tree_of_realizes {p ℓ : ℕ} {F : Finset ℕ} {b : Fin ℓ → ℕ}
    (hinj : Set.InjOn (digs p ℓ) F) (hE : Realizes b (F.image (digs p ℓ))) (β : ℕ → ℕ)
    (hβ : ∀ i : Fin ℓ, b i = β i) : Tree p ℓ β F := by
  intro m hm y₀ hy₀
  have := realizes_card_agree hE β hβ m hm (digs p ℓ y₀) (mem_image_of_mem _ hy₀)
  rw [filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _)),
    card_image_of_injOn hinj] at this
  rw [← this]
  congr 2
  exact filter_congr (fun y _ => (agree_digs_iff hm).symm)

theorem card_classes {p ℓ u : ℕ} {β : ℕ → ℕ} {F : Finset ℕ} (hT : Tree p ℓ β F)
    (hF : F.Nonempty) (hu : u ≤ ℓ) : (F.image (· % p ^ u)).card = ∏ i ∈ range u, β i := by
  have h1 : F.card * ∏ i ∈ range u, β i = (F.image (· % p ^ u)).card * F.card := by
    calc F.card * ∏ i ∈ range u, β i
        = (∑ c ∈ F.image (· % p ^ u), (F.filter (fun y => y % p ^ u = c)).card) *
            ∏ i ∈ range u, β i := by rw [← card_eq_sum_card_image]
      _ = ∑ c ∈ F.image (· % p ^ u), (F.filter (fun y => y % p ^ u = c)).card *
            ∏ i ∈ range u, β i := sum_mul _ _ _
      _ = ∑ c ∈ F.image (· % p ^ u), F.card := by
          refine sum_congr rfl (fun c hc => ?_)
          obtain ⟨y₀, hy₀, rfl⟩ := mem_image.1 hc
          exact hT u hu y₀ hy₀
      _ = (F.image (· % p ^ u)).card * F.card := by rw [sum_const, smul_eq_mul]
  have h2 : 0 < F.card := card_pos.2 hF
  rw [mul_comm] at h1
  exact (Nat.eq_of_mul_eq_mul_right h2 h1).symm

theorem harmonic_sum_le (p : ℕ) : ∑ c ∈ Icc 1 p, ((c : ℝ))⁻¹ ≤ 1 + Real.log p := by
  have := harmonic_le_one_add_log p
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  exact this

theorem sum_prod_inv (ℓ p : ℕ) :
    ∑ b ∈ Fintype.piFinset (fun _ : Fin ℓ => Icc 1 p), ∏ i, ((b i : ℝ))⁻¹ =
      (∑ c ∈ Icc 1 p, ((c : ℝ))⁻¹) ^ ℓ := by
  rw [← Finset.prod_univ_sum (fun _ : Fin ℓ => Icc 1 p) (fun _ c => ((c : ℝ))⁻¹), prod_const,
    card_univ, Fintype.card_fin]

theorem exists_good_u (δ : ℝ) (p ℓ : ℕ) (hp : 1 < p) (β : ℕ → ℕ) (hβ : ∀ i < ℓ, 1 ≤ β i) :
    ∃ u ≤ ℓ, (∀ j, u + j ≤ ℓ → (p : ℝ) ^ ((1 - δ) * j) ≤ ∏ i ∈ Ico u (u + j), (β i : ℝ)) ∧
      (∏ i ∈ range u, (β i : ℝ)) ≤ (p : ℝ) ^ ((1 - δ) * u) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set f : ℕ → ℝ := fun u => (∏ i ∈ range u, (β i : ℝ)) * (p : ℝ) ^ (-((1 - δ) * u)) with hf
  obtain ⟨u, hu, hmin⟩ := (range (ℓ + 1)).exists_min_image f ⟨0, mem_range.2 (Nat.succ_pos ℓ)⟩
  rw [mem_range] at hu
  have hPpos : ∀ v ≤ ℓ, 0 < ∏ i ∈ range v, (β i : ℝ) := fun v hv =>
    prod_pos (fun i hi => by
      have := hβ i (by rw [mem_range] at hi; omega)
      exact_mod_cast (by omega : 0 < β i))
  refine ⟨u, by omega, fun j hj => ?_, ?_⟩
  · have h := hmin (u + j) (mem_range.2 (by omega))
    simp only [hf] at h
    rw [← prod_range_mul_prod_Ico _ (Nat.le_add_right u j)] at h
    have e : -((1 - δ) * ((u + j : ℕ) : ℝ)) = -((1 - δ) * u) + -((1 - δ) * j) := by
      push_cast; ring
    rw [e, Real.rpow_add hp0] at h
    have hA : 0 < (∏ i ∈ range u, (β i : ℝ)) * (p : ℝ) ^ (-((1 - δ) * u)) :=
      mul_pos (hPpos u (by omega)) (Real.rpow_pos_of_pos hp0 _)
    have h2 : 1 ≤ (∏ i ∈ Ico u (u + j), (β i : ℝ)) * (p : ℝ) ^ (-((1 - δ) * j)) := by
      by_contra hlt
      have := mul_lt_mul_of_pos_left (not_le.1 hlt) hA
      nlinarith
    rw [Real.rpow_neg hp0.le] at h2
    have hpj : 0 < (p : ℝ) ^ ((1 - δ) * j) := Real.rpow_pos_of_pos hp0 _
    rw [← div_eq_mul_inv, le_div_iff₀ hpj, one_mul] at h2
    exact h2
  · have h := hmin 0 (mem_range.2 (by omega))
    simp only [hf, range_zero, prod_empty, CharP.cast_eq_zero, mul_zero, neg_zero,
      Real.rpow_zero, mul_one] at h
    rw [Real.rpow_neg hp0.le] at h
    have hpu : 0 < (p : ℝ) ^ ((1 - δ) * u) := Real.rpow_pos_of_pos hp0 _
    rw [← div_eq_mul_inv, div_le_one hpu] at h
    exact h


/-! ### The step at one prime -/

/-- Real-power bookkeeping: `(p ^ ℓ) ^ x = p ^ (ℓ x)`. -/
theorem pow_rpow_eq {p : ℝ} (hp : 0 ≤ p) (ℓ : ℕ) (x : ℝ) : (p ^ ℓ) ^ x = p ^ ((ℓ : ℝ) * x) :=
  (Real.rpow_natCast_mul hp ℓ x).symm

/-- The step at one prime `p` (the largest), for prefixes `x = s mod N'` at the smaller primes:
either `p` is retained, with `u ≤ ℓ/2` fixed digits and the fibre bounds for the continuations
`C x`, or `p` is discarded and each prefix keeps a single continuation. -/
theorem step (δ : ℝ) (hδ : 0 < δ) (p ℓ N' : ℕ) (hp : p.Prime)
    (hlog : 1 + Real.log p ≤ (p : ℝ) ^ (δ / 8))
    (A : Finset ℕ) (hA : A.Nonempty)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, a % N' = a' % N' → a ≡ a' [MOD p ^ ℓ] → a = a') :
    ∃ X ⊆ A.image (· % N'), X.Nonempty ∧ ∃ C : ℕ → Finset ℕ,
      (∀ x ∈ X, (C x).Nonempty ∧ ∀ s ∈ C x, s ∈ A ∧ s % N' = x) ∧
      ((∃ u, 2 * u ≤ ℓ ∧ (∀ x ∈ X, ∀ s ∈ C x, ∀ x' ∈ X, ∀ s' ∈ C x', s ≡ s' [MOD p ^ u]) ∧
          (∀ x ∈ X, ∀ j ∈ Icc 1 (ℓ - u), ∀ c,
            (((C x).filter (fun s => s ≡ c [MOD p ^ (u + j)])).card : ℝ) ≤
              (p : ℝ) ^ (-(1 - δ) * (j : ℝ)) * (C x).card) ∧
          (A.card : ℝ) ≤ X.card * ((p : ℝ) ^ ℓ) ^ (1 + δ / 8)) ∨
        ((∀ x ∈ X, (C x).card = 1) ∧
          (A.card : ℝ) * ((p : ℝ) ^ ℓ) ^ (δ / 2) ≤ X.card * ((p : ℝ) ^ ℓ) ^ (1 + δ / 8))) := by
  classical
  have hp1 : 1 < p := hp.one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1r : (1 : ℝ) ≤ p := by exact_mod_cast hp1.le
  set X₀ := A.image (· % N') with hX₀
  set Ax : ℕ → Finset ℕ := fun x => A.filter (fun a => a % N' = x) with hAx
  have hdinj : ∀ x, Set.InjOn (digs p ℓ) (Ax x) := by
    intro x y hy z hz hyz
    rw [mem_coe, hAx, mem_filter] at hy hz
    exact hinj y hy.1 z hz.1 (hy.2.trans hz.2.symm)
      ((agree_digs_iff le_rfl).1 (fun i _ => congrFun hyz i))
  have hfam : ∀ x, ∃ Bx : Finset (Fin ℓ → ℕ), ((Ax x).image (digs p ℓ)).card ≤ Bx.card ∧
      ∀ b ∈ Bx, ∃ E ⊆ (Ax x).image (digs p ℓ), Realizes b E :=
    fun x => exists_realizing_family _
  choose Bf hBcard hBreal using hfam
  set Ω := Fintype.piFinset (fun _ : Fin ℓ => Icc 1 p) with hΩ
  set β : (Fin ℓ → ℕ) → ℕ → ℕ := fun b i => if h : i < ℓ then b ⟨i, h⟩ else 1 with hβdef
  have hβ : ∀ b (i : Fin ℓ), b i = β b i := fun b i => by simp [hβdef, i.isLt]
  have htree : ∀ x, ∀ b ∈ Bf x, b ∈ Ω ∧ ∃ F ⊆ Ax x, F.Nonempty ∧ Tree p ℓ (β b) F := by
    intro x b hb
    obtain ⟨E, hEsub, hE⟩ := hBreal x b hb
    set F := (Ax x).filter (fun y => digs p ℓ y ∈ E) with hF
    have hFE : F.image (digs p ℓ) = E := by
      ext e
      simp only [hF, mem_image, mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩
        exact hy
      · intro he
        obtain ⟨y, hy, rfl⟩ := mem_image.1 (hEsub he)
        exact ⟨y, ⟨hy, he⟩, rfl⟩
    refine ⟨?_, F, filter_subset _ _, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [mem_Icc]
      refine ⟨hE.one_le i, (hE.le_card_image i).trans ?_⟩
      calc (E.image (fun e => e i)).card ≤ (range p).card := by
            refine card_le_card (fun v hv => ?_)
            obtain ⟨e, he, rfl⟩ := mem_image.1 hv
            obtain ⟨y, _, rfl⟩ := mem_image.1 (hEsub he)
            exact mem_range.2 (Nat.mod_lt _ hp.pos)
        _ = p := card_range p
    · rw [← hFE] at hE
      exact hE.nonempty.of_image
    · rw [← hFE] at hE
      exact tree_of_realizes ((hdinj x).mono (filter_subset _ _)) hE (β b) (hβ b)
  -- counting the pairs `(x, b)`
  have hsumN : A.card ≤ ∑ b ∈ Ω, (X₀.filter (fun x => b ∈ Bf x)).card := by
    calc A.card = ∑ x ∈ X₀, (Ax x).card := card_eq_sum_card_image _ _
      _ = ∑ x ∈ X₀, ((Ax x).image (digs p ℓ)).card :=
          sum_congr rfl (fun x _ => (card_image_of_injOn (hdinj x)).symm)
      _ ≤ ∑ x ∈ X₀, (Bf x).card := sum_le_sum (fun x _ => hBcard x)
      _ = ∑ x ∈ X₀, ∑ b ∈ Ω, if b ∈ Bf x then 1 else 0 := by
          refine sum_congr rfl (fun x _ => ?_)
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2]
          intro b hb
          exact (htree x b hb).1
      _ = ∑ b ∈ Ω, (X₀.filter (fun x => b ∈ Bf x)).card := by
          rw [sum_comm]
          exact sum_congr rfl (fun b _ => (card_filter _ _).symm)
  -- the weighted pigeonhole: choose `b` maximizing `|X_b| ∏ b_i`
  set g : (Fin ℓ → ℕ) → ℝ := fun b =>
    ((X₀.filter (fun x => b ∈ Bf x)).card : ℝ) * ∏ i, (b i : ℝ) with hg
  have hΩne : Ω.Nonempty := ⟨fun _ => 1, by
    rw [Fintype.mem_piFinset]; intro i; exact mem_Icc.2 ⟨le_rfl, hp1.le⟩⟩
  obtain ⟨b, hbΩ, hbmax⟩ := Ω.exists_max_image g hΩne
  have hbpos : ∀ b' ∈ Ω, ∀ i, (1 : ℝ) ≤ b' i := fun b' hb' i => by
    have := Fintype.mem_piFinset.1 hb' i
    exact_mod_cast (mem_Icc.1 this).1
  have hmain : (A.card : ℝ) ≤ g b * ((p : ℝ) ^ ℓ) ^ (δ / 8) := by
    have h1 : (A.card : ℝ) ≤ ∑ b' ∈ Ω, ((X₀.filter (fun x => b' ∈ Bf x)).card : ℝ) := by
      exact_mod_cast hsumN
    have h2 : ∑ b' ∈ Ω, ((X₀.filter (fun x => b' ∈ Bf x)).card : ℝ) ≤
        ∑ b' ∈ Ω, g b * ∏ i, ((b' i : ℝ))⁻¹ := by
      refine sum_le_sum (fun b' hb' => ?_)
      have hpos : 0 < ∏ i, (b' i : ℝ) :=
        prod_pos (fun i _ => lt_of_lt_of_le one_pos (hbpos b' hb' i))
      have := hbmax b' hb'
      rw [prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos]
      exact this
    have h3 : ∑ b' ∈ Ω, g b * ∏ i, ((b' i : ℝ))⁻¹ =
        g b * (∑ c ∈ Icc 1 p, ((c : ℝ))⁻¹) ^ ℓ := by
      rw [← mul_sum, sum_prod_inv]
    have h4 : (∑ c ∈ Icc 1 p, ((c : ℝ))⁻¹) ^ ℓ ≤ ((p : ℝ) ^ ℓ) ^ (δ / 8) := by
      rw [pow_rpow_eq hp0.le, mul_comm (ℓ : ℝ), Real.rpow_mul_natCast hp0.le]
      exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
        ((harmonic_sum_le p).trans hlog) ℓ
    have hg0 : 0 ≤ g b :=
      mul_nonneg (Nat.cast_nonneg _) (prod_nonneg (fun i _ => Nat.cast_nonneg _))
    calc (A.card : ℝ) ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hg0
  set Xb := X₀.filter (fun x => b ∈ Bf x) with hXb
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  have hXbne : Xb.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    have : g b = 0 := by simp only [hg, ← hXb, h0, card_empty, Nat.cast_zero, zero_mul]
    rw [this, zero_mul] at hmain
    linarith
  have hF : ∀ x ∈ Xb, ∃ F ⊆ Ax x, F.Nonempty ∧ Tree p ℓ (β b) F :=
    fun x hx => (htree x b (mem_filter.1 hx).2).2
  choose! F hFsub hFne hFtree using hF
  have hβb : ∀ i (hi : i < ℓ), β b i = b ⟨i, hi⟩ := fun i hi => by simp [hβdef, hi]
  have hβ1 : ∀ i < ℓ, 1 ≤ β b i := fun i hi => by
    rw [hβb i hi]; exact (mem_Icc.1 (Fintype.mem_piFinset.1 hbΩ ⟨i, hi⟩)).1
  have hβp : ∀ i < ℓ, β b i ≤ p := fun i hi => by
    rw [hβb i hi]; exact (mem_Icc.1 (Fintype.mem_piFinset.1 hbΩ ⟨i, hi⟩)).2
  obtain ⟨u, huℓ, hgood, hPu⟩ := exists_good_u δ p ℓ hp1 (β b) hβ1
  set Pr : ℕ → ℝ := fun m => ∏ i ∈ range m, ((β b i : ℕ) : ℝ) with hPr
  have hPrpos : ∀ m ≤ ℓ, 0 < Pr m := fun m hm => prod_pos (fun i hi => by
    have := hβ1 i (by rw [mem_range] at hi; omega)
    exact_mod_cast (by omega : 0 < β b i))
  have hgb : g b = Xb.card * Pr ℓ := by
    simp only [hg, ← hXb, hPr]
    congr 1
    rw [← Fin.prod_univ_eq_prod_range (fun i => ((β b i : ℕ) : ℝ)) ℓ]
    exact prod_congr rfl (fun i _ => by rw [hβ b i])
  have hsplit : Pr ℓ ≤ Pr u * (p : ℝ) ^ (ℓ - u) := by
    simp only [hPr]
    rw [← prod_range_mul_prod_Ico _ huℓ]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg (fun _ _ => by positivity))
    calc ∏ i ∈ Ico u ℓ, ((β b i : ℕ) : ℝ) ≤ ∏ i ∈ Ico u ℓ, (p : ℝ) :=
          prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => by
            have := hβp i (mem_Ico.1 hi).2
            exact_mod_cast this)
      _ = (p : ℝ) ^ (ℓ - u) := by rw [prod_const, Nat.card_Ico]
  have hQ : ∀ x : ℝ, ((p : ℝ) ^ ℓ) ^ x = (p : ℝ) ^ ((ℓ : ℝ) * x) := pow_rpow_eq hp0.le ℓ
  have hQ1 : ((p : ℝ) ^ ℓ) ^ (1 + δ / 8) = (p : ℝ) ^ ℓ * ((p : ℝ) ^ ℓ) ^ (δ / 8) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  rw [hgb] at hmain
  by_cases hcase : 2 * u ≤ ℓ
  · -- retain `p`: fix the most common class modulo `p ^ u`
    set K : ℕ → Finset ℕ := fun x => (F x).image (· % p ^ u) with hK
    have hKcard : ∀ x ∈ Xb, (K x).card = ∏ i ∈ range u, β b i :=
      fun x hx => card_classes (hFtree x hx) (hFne x hx) huℓ
    have hKsub : ∀ x, K x ⊆ range (p ^ u) := fun x c hc => by
      obtain ⟨y, _, rfl⟩ := mem_image.1 hc
      exact mem_range.2 (Nat.mod_lt _ (pow_pos hp.pos u))
    have hdc : ∑ c ∈ range (p ^ u), (Xb.filter (fun x => c ∈ K x)).card =
        Xb.card * ∏ i ∈ range u, β b i := by
      calc ∑ c ∈ range (p ^ u), (Xb.filter (fun x => c ∈ K x)).card
          = ∑ c ∈ range (p ^ u), ∑ x ∈ Xb, if c ∈ K x then 1 else 0 :=
            sum_congr rfl (fun c _ => card_filter _ _)
        _ = ∑ x ∈ Xb, ∑ c ∈ range (p ^ u), if c ∈ K x then 1 else 0 := sum_comm
        _ = ∑ x ∈ Xb, (K x).card := sum_congr rfl (fun x _ => by
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hKsub x)])
        _ = ∑ x ∈ Xb, ∏ i ∈ range u, β b i := sum_congr rfl (fun x hx => hKcard x hx)
        _ = Xb.card * ∏ i ∈ range u, β b i := by rw [sum_const, smul_eq_mul]
    have hpu : (0 : ℝ) < ((p ^ u : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos u
    obtain ⟨c, -, hcbig⟩ : ∃ c ∈ range (p ^ u), (Xb.card : ℝ) * Pr u / ((p ^ u : ℕ) : ℝ) ≤
        (Xb.filter (fun x => c ∈ K x)).card := by
      refine exists_le_of_sum_le ⟨0, mem_range.2 (pow_pos hp.pos u)⟩ (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hpu.ne', ← Nat.cast_sum, hdc]
      simp only [hPr]
      push_cast
      rfl
    set X := Xb.filter (fun x => c ∈ K x) with hX
    have hXsub : X ⊆ Xb := filter_subset _ _
    have hXcount : (Xb.card : ℝ) * Pr u ≤ X.card * (p : ℝ) ^ u := by
      rw [div_le_iff₀ hpu] at hcbig
      push_cast at hcbig
      exact hcbig
    have hXne : X.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      rw [h0, card_empty, Nat.cast_zero, zero_mul] at hXcount
      have : (0 : ℝ) < Xb.card * Pr u :=
        mul_pos (by exact_mod_cast card_pos.2 hXbne) (hPrpos u huℓ)
      linarith
    refine ⟨X, hXsub.trans (filter_subset _ _), hXne,
      fun x => (F x).filter (fun s => s % p ^ u = c),
      fun x hx => ⟨?_, fun s hs => ?_⟩, Or.inl ⟨u, hcase, ?_, ?_, ?_⟩⟩
    · obtain ⟨y, hy, hyc⟩ := mem_image.1 (mem_filter.1 hx).2
      exact ⟨y, mem_filter.2 ⟨hy, hyc⟩⟩
    · have := hFsub x (hXsub hx) (mem_filter.1 hs).1
      rw [hAx, mem_filter] at this
      exact this
    · intro x hx s hs x' hx' s' hs'
      exact (mem_filter.1 hs).2.trans (mem_filter.1 hs').2.symm
    · intro x hx j hj c'
      rw [mem_Icc] at hj
      have hxb := hXsub hx
      set Cx := (F x).filter (fun s => s % p ^ u = c) with hCx
      by_cases hne : (Cx.filter (fun s => s ≡ c' [MOD p ^ (u + j)])).Nonempty
      · obtain ⟨s₀, hs₀⟩ := hne
        rw [mem_filter] at hs₀
        have hs₀F := mem_filter.1 hs₀.1
        have hsub : Cx.filter (fun s => s ≡ c' [MOD p ^ (u + j)]) ⊆
            (F x).filter (fun s => s ≡ s₀ [MOD p ^ (u + j)]) := fun s hs => by
          rw [mem_filter] at hs ⊢
          exact ⟨(mem_filter.1 hs.1).1, hs.2.trans hs₀.2.symm⟩
        have hCx' : Cx = (F x).filter (fun s => s ≡ s₀ [MOD p ^ u]) :=
          filter_congr (fun s _ => by rw [Nat.ModEq, hs₀F.2])
        have t1 := hFtree x hxb (u + j) (by omega) s₀ hs₀F.1
        have t2 := hFtree x hxb u huℓ s₀ hs₀F.1
        rw [← hCx'] at t2
        have hle := card_le_card hsub
        set n := (Cx.filter (fun s => s ≡ c' [MOD p ^ (u + j)])).card with hn
        have hnN : n * ∏ i ∈ range (u + j), β b i ≤ Cx.card * ∏ i ∈ range u, β b i := by
          rw [t2, ← t1]
          exact Nat.mul_le_mul_right _ hle
        have hnR : (n : ℝ) * Pr (u + j) ≤ Cx.card * Pr u := by
          simp only [hPr]
          exact_mod_cast hnN
        have hsplit2 : Pr (u + j) = Pr u * ∏ i ∈ Ico u (u + j), ((β b i : ℕ) : ℝ) := by
          simp only [hPr]
          rw [prod_range_mul_prod_Ico _ (Nat.le_add_right u j)]
        have hgj := hgood j (by omega)
        have hpj : 0 < (p : ℝ) ^ ((1 - δ) * j) := Real.rpow_pos_of_pos hp0 _
        have hPu0 := hPrpos u huℓ
        rw [show -(1 - δ) * (j : ℝ) = -((1 - δ) * j) by ring, Real.rpow_neg hp0.le,
          ← div_eq_inv_mul, le_div_iff₀ hpj]
        rw [hsplit2] at hnR
        have h3 : (n : ℝ) * (p : ℝ) ^ ((1 - δ) * j) * Pr u ≤ Cx.card * Pr u := by
          calc (n : ℝ) * (p : ℝ) ^ ((1 - δ) * j) * Pr u
              = (n : ℝ) * (Pr u * (p : ℝ) ^ ((1 - δ) * j)) := by ring
            _ ≤ (n : ℝ) * (Pr u * ∏ i ∈ Ico u (u + j), ((β b i : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgj hPu0.le)
                  (Nat.cast_nonneg _)
            _ ≤ Cx.card * Pr u := hnR
        exact le_of_mul_le_mul_right h3 hPu0
      · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero]
        exact mul_nonneg (Real.rpow_nonneg hp0.le _) (Nat.cast_nonneg _)
    · rw [hQ1]
      have hq8 : (0 : ℝ) ≤ ((p : ℝ) ^ ℓ) ^ (δ / 8) := by positivity
      have hXb0 : (0 : ℝ) ≤ Xb.card := Nat.cast_nonneg _
      calc (A.card : ℝ) ≤ Xb.card * Pr ℓ * ((p : ℝ) ^ ℓ) ^ (δ / 8) := hmain
        _ ≤ Xb.card * (Pr u * (p : ℝ) ^ (ℓ - u)) * ((p : ℝ) ^ ℓ) ^ (δ / 8) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsplit hXb0) hq8
        _ = (Xb.card * Pr u) * (p : ℝ) ^ (ℓ - u) * ((p : ℝ) ^ ℓ) ^ (δ / 8) := by ring
        _ ≤ (X.card * (p : ℝ) ^ u) * (p : ℝ) ^ (ℓ - u) * ((p : ℝ) ^ ℓ) ^ (δ / 8) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXcount (by positivity)) hq8
        _ = X.card * ((p : ℝ) ^ ℓ * ((p : ℝ) ^ ℓ) ^ (δ / 8)) := by
            rw [mul_assoc (X.card : ℝ), ← pow_add, Nat.add_sub_cancel' huℓ]
            ring
  · -- discard `p`
    have hy : ∀ x ∈ Xb, ∃ y, y ∈ F x := fun x hx => hFne x hx
    choose! y hyF using hy
    refine ⟨Xb, filter_subset _ _, hXbne, fun x => {y x},
      fun x hx => ⟨singleton_nonempty _, fun s hs => ?_⟩,
      Or.inr ⟨fun x _ => card_singleton _, ?_⟩⟩
    · rw [mem_singleton] at hs
      subst hs
      have := hFsub x hx (hyF x hx)
      rw [hAx, mem_filter] at this
      exact this
    · have e1 : Pr ℓ ≤ (p : ℝ) ^ ((1 - δ) * u) * (p : ℝ) ^ (ℓ - u) :=
        hsplit.trans (mul_le_mul_of_nonneg_right hPu (by positivity))
      have h2u : (ℓ : ℝ) ≤ 2 * u := by exact_mod_cast (by omega : ℓ ≤ 2 * u)
      have e2 : (p : ℝ) ^ ((1 - δ) * u) * (p : ℝ) ^ (ℓ - u) * ((p : ℝ) ^ ℓ) ^ (δ / 2) ≤
          (p : ℝ) ^ ℓ := by
        rw [hQ, ← Real.rpow_natCast (p : ℝ) (ℓ - u), ← Real.rpow_natCast (p : ℝ) ℓ,
          ← Real.rpow_add hp0, ← Real.rpow_add hp0]
        apply Real.rpow_le_rpow_of_exponent_le hp1r
        push_cast [Nat.cast_sub huℓ]
        nlinarith [mul_nonneg hδ.le (sub_nonneg.2 h2u)]
      rw [hQ1]
      have hXb0 : (0 : ℝ) ≤ Xb.card := Nat.cast_nonneg _
      have hq8 : (0 : ℝ) ≤ ((p : ℝ) ^ ℓ) ^ (δ / 8) := by positivity
      have hq2 : (0 : ℝ) ≤ ((p : ℝ) ^ ℓ) ^ (δ / 2) := by positivity
      calc (A.card : ℝ) * ((p : ℝ) ^ ℓ) ^ (δ / 2)
          ≤ Xb.card * Pr ℓ * ((p : ℝ) ^ ℓ) ^ (δ / 8) * ((p : ℝ) ^ ℓ) ^ (δ / 2) :=
            mul_le_mul_of_nonneg_right hmain hq2
        _ ≤ Xb.card * ((p : ℝ) ^ ((1 - δ) * u) * (p : ℝ) ^ (ℓ - u)) *
              ((p : ℝ) ^ ℓ) ^ (δ / 8) * ((p : ℝ) ^ ℓ) ^ (δ / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left e1 hXb0) hq8) hq2
        _ = Xb.card * ((p : ℝ) ^ ((1 - δ) * u) * (p : ℝ) ^ (ℓ - u) *
              ((p : ℝ) ^ ℓ) ^ (δ / 2)) * ((p : ℝ) ^ ℓ) ^ (δ / 8) := by ring
        _ ≤ Xb.card * (p : ℝ) ^ ℓ * ((p : ℝ) ^ ℓ) ^ (δ / 8) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hXb0) hq8
        _ = Xb.card * ((p : ℝ) ^ ℓ * ((p : ℝ) ^ ℓ) ^ (δ / 8)) := by ring


theorem spr_of_fib {δ : ℝ} {p u ℓ : ℕ} {C : Finset ℕ} (hinj : Set.InjOn (· % p ^ ℓ) C)
    (hfib : ∀ j ∈ Icc 1 (ℓ - u), ∀ c,
      ((C.filter (fun s => s ≡ c [MOD p ^ (u + j)])).card : ℝ) ≤
        (p : ℝ) ^ (-(1 - δ) * (j : ℝ)) * C.card) :
    Spr δ p u ℓ (C.image (· % p ^ ℓ)) := by
  intro j hj c
  rw [card_image_of_injOn hinj, filter_image]
  have hj' := mem_Icc.1 hj
  have hfe : C.filter (fun s => s % p ^ ℓ ≡ c [MOD p ^ (u + j)]) =
      C.filter (fun s => s ≡ c [MOD p ^ (u + j)]) := by
    refine filter_congr (fun s _ => ?_)
    have hd : p ^ (u + j) ∣ p ^ ℓ := pow_dvd_pow p (by omega)
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ hd]
  rw [hfe]
  exact (Nat.cast_le.2 card_image_le).trans (hfib j hj c)

/-- The output of the first pass for the primes in `P`. -/
def Out (δ : ℝ) (ℓ : ℕ → ℕ) (P : Finset ℕ) (A : Finset ℕ) : Prop :=
  ∃ R ⊆ P, ∃ u : ℕ → ℕ, ∃ A' ⊆ A, A'.Nonempty ∧
    (∀ q ∈ R, 2 * u q ≤ ℓ q) ∧
    (∀ q ∈ R, ∀ s ∈ A', ∀ s' ∈ A', s ≡ s' [MOD q ^ u q]) ∧
    (∀ s ∈ A', ∀ s' ∈ A', (∀ q ∈ R, s ≡ s' [MOD q ^ ℓ q]) → s = s') ∧
    (∀ q ∈ R, ∀ s ∈ A', Spr δ q (u q) (ℓ q) ((A'.filter
      (fun s' => ∀ q' ∈ R, q' < q → s' ≡ s [MOD q' ^ ℓ q'])).image (· % q ^ ℓ q))) ∧
    (A.card : ℝ) * (((∏ q ∈ P \ R, q ^ ℓ q : ℕ) : ℝ)) ^ (δ / 2) ≤
      (((∏ q ∈ P, q ^ ℓ q : ℕ) : ℝ)) ^ (1 + δ / 8)

/-- Both passes of the proof of `trim`, by induction on the set `P` of primes. -/
theorem claim (δ : ℝ) (hδ : 0 < δ) (ℓ : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 1 ≤ ℓ q ∧ 1 + Real.log q ≤ (q : ℝ) ^ (δ / 8))
    (A : Finset ℕ) (hA : A.Nonempty)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, a ≡ a' [MOD ∏ q ∈ P, q ^ ℓ q] → a = a') :
    Out δ ℓ P A := by
  classical
  induction P using Finset.induction_on_max generalizing A with
  | empty =>
    have hA1 : A.card = 1 := by
      have h1 : A.card ≤ 1 := Finset.card_le_one.2
        (fun a ha a' ha' => hinj a ha a' ha' (by rw [prod_empty]; exact Nat.modEq_one))
      have h2 : 0 < A.card := card_pos.2 hA
      omega
    refine ⟨∅, empty_subset _, fun _ => 0, A, subset_rfl, hA, by simp, by simp,
      fun s hs s' hs' _ => hinj s hs s' hs' (by rw [prod_empty]; exact Nat.modEq_one),
      by simp, ?_⟩
    simp [hA1]
  | insert p P' hlt ih =>
    have hpP' : p ∉ P' := fun h => lt_irrefl p (hlt p h)
    have hPp := hP p (mem_insert_self p P')
    have hP' : ∀ q ∈ P', q.Prime ∧ 1 ≤ ℓ q ∧ 1 + Real.log q ≤ (q : ℝ) ^ (δ / 8) :=
      fun q hq => hP q (mem_insert_of_mem hq)
    have hp := hPp.1
    set N' := ∏ q ∈ P', q ^ ℓ q with hN'
    have hcop : Nat.Coprime (p ^ ℓ p) N' := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      exact Nat.Coprime.pow _ _
        ((Nat.coprime_primes hp (hP' q hq).1).2 (fun h => (hlt q hq).ne h.symm))
    rw [prod_insert hpP'] at hinj
    have hinjs : ∀ a ∈ A, ∀ a' ∈ A, a % N' = a' % N' → a ≡ a' [MOD p ^ ℓ p] → a = a' :=
      fun a ha a' ha' h1 h2 =>
        hinj a ha a' ha' ((Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h2, h1⟩)
    obtain ⟨X, hXA, hXne, C, hC, hcase⟩ := step δ hδ p (ℓ p) N' hp hPp.2.2 A hA hinjs
    have hXlt : ∀ x ∈ X, x % N' = x := fun x hx => by
      obtain ⟨a, _, rfl⟩ := mem_image.1 (hXA hx)
      exact Nat.mod_mod _ _
    obtain ⟨R', hR'P', u', X', hX'X, hX'ne, hu', hcong', hinj', hspr', hcount'⟩ :=
      ih hP' X hXne (fun x hx x' hx' h => by rw [← hXlt x hx, ← hXlt x' hx']; exact h)
    set A'' := X'.biUnion C with hA''
    have hmem : ∀ s ∈ A'', s ∈ A ∧ s % N' ∈ X' ∧ s ∈ C (s % N') := by
      intro s hs
      obtain ⟨x, hx, hsx⟩ := mem_biUnion.1 hs
      have := (hC x (hX'X hx)).2 s hsx
      rw [this.2]
      exact ⟨this.1, hx, hsx⟩
    have hmem' : ∀ x ∈ X', ∀ s ∈ C x, s ∈ A'' := fun x hx s hs => mem_biUnion.2 ⟨x, hx, hs⟩
    have hA''A : A'' ⊆ A := fun s hs => (hmem s hs).1
    have hA''ne : A''.Nonempty := by
      obtain ⟨x, hx⟩ := hX'ne
      obtain ⟨s, hs⟩ := (hC x (hX'X hx)).1
      exact ⟨s, hmem' x hx s hs⟩
    have hmodq : ∀ q ∈ P', ∀ e ≤ ℓ q, ∀ s, s ≡ s % N' [MOD q ^ e] := by
      intro q hq e he s
      exact (Nat.mod_modEq s N').symm.of_dvd
        ((pow_dvd_pow q he).trans (dvd_prod_of_mem (fun q => q ^ ℓ q) hq))
    have hR'lt : ∀ q ∈ R', q < p := fun q hq => hlt q (hR'P' hq)
    have hold_b : ∀ q ∈ R', ∀ s ∈ A'', ∀ s' ∈ A'', s ≡ s' [MOD q ^ u' q] := by
      intro q hq s hs s' hs'
      have he : u' q ≤ ℓ q := by have := hu' q hq; omega
      exact ((hmodq q (hR'P' hq) _ he s).trans
        (hcong' q hq _ (hmem s hs).2.1 _ (hmem s' hs').2.1)).trans
        (hmodq q (hR'P' hq) _ he s').symm
    have hold_c : ∀ s ∈ A'', ∀ s' ∈ A'', (∀ q ∈ R', s ≡ s' [MOD q ^ ℓ q]) →
        s % N' = s' % N' := by
      intro s hs s' hs' h
      refine hinj' _ (hmem s hs).2.1 _ (hmem s' hs').2.1 (fun q hq => ?_)
      exact ((hmodq q (hR'P' hq) _ le_rfl s).symm.trans (h q hq)).trans
        (hmodq q (hR'P' hq) _ le_rfl s')
    have hold_d : ∀ q ∈ R', ∀ s ∈ A'', Spr δ q (u' q) (ℓ q) ((A''.filter
        (fun s' => ∀ q' ∈ R', q' < q → s' ≡ s [MOD q' ^ ℓ q'])).image (· % q ^ ℓ q)) := by
      intro q hq s hs
      have := hspr' q hq (s % N') (hmem s hs).2.1
      convert this using 1
      ext v
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨s', ⟨hs', hagree⟩, rfl⟩
        refine ⟨s' % N', ⟨(hmem s' hs').2.1, fun q' hq' hlt' => ?_⟩, ?_⟩
        · have hq'P := hR'P' hq'
          exact ((hmodq q' hq'P _ le_rfl s').symm.trans (hagree q' hq' hlt')).trans
            (hmodq q' hq'P _ le_rfl s)
        · exact (hmodq q (hR'P' hq) _ le_rfl s').symm
      · rintro ⟨x', ⟨hx', hagree⟩, rfl⟩
        obtain ⟨s', hs'⟩ := (hC x' (hX'X hx')).1
        have hs'x := ((hC x' (hX'X hx')).2 s' hs').2
        refine ⟨s', ⟨hmem' x' hx' s' hs', fun q' hq' hlt' => ?_⟩, ?_⟩
        · have hq'P := hR'P' hq'
          have h1 := hmodq q' hq'P _ le_rfl s'
          rw [hs'x] at h1
          exact (h1.trans (hagree q' hq' hlt')).trans (hmodq q' hq'P _ le_rfl s).symm
        · have h1 := hmodq q (hR'P' hq) _ le_rfl s'
          rw [hs'x] at h1
          exact h1
    have hQ0 : (0 : ℝ) ≤ (p : ℝ) ^ ℓ p := by positivity
    have hprod : (((∏ q ∈ insert p P', q ^ ℓ q : ℕ) : ℝ)) ^ (1 + δ / 8) =
        ((p : ℝ) ^ ℓ p) ^ (1 + δ / 8) * ((N' : ℕ) : ℝ) ^ (1 + δ / 8) := by
      rw [prod_insert hpP', Nat.cast_mul, Nat.cast_pow, Real.mul_rpow hQ0 (Nat.cast_nonneg _)]
    rcases hcase with ⟨u, h2u, hcongp, hfib, hcountp⟩ | ⟨hC1, hcountp⟩
    · -- `p` is retained
      refine ⟨insert p R', insert_subset_insert p hR'P', fun q => if q = p then u else u' q,
        A'', hA''A, hA''ne, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases mem_insert.1 hq with hqp | hq
        · rw [hqp]
          simp only [↓reduceIte]
          exact h2u
        · simp only [(hR'lt q hq).ne, ↓reduceIte]
          exact hu' q hq
      · intro q hq s hs s' hs'
        rcases mem_insert.1 hq with hqp | hq
        · rw [hqp]
          simp only [↓reduceIte]
          exact hcongp _ (hX'X (hmem s hs).2.1) s (hmem s hs).2.2 _ (hX'X (hmem s' hs').2.1) s'
            (hmem s' hs').2.2
        · simp only [(hR'lt q hq).ne, ↓reduceIte]
          exact hold_b q hq s hs s' hs'
      · intro s hs s' hs' h
        have hx := hold_c s hs s' hs' (fun q hq => h q (mem_insert_of_mem hq))
        exact hinjs s (hmem s hs).1 s' (hmem s' hs').1 hx (h p (mem_insert_self p R'))
      · intro q hq s hs
        rcases mem_insert.1 hq with hqp | hq
        · rw [hqp]
          simp only [↓reduceIte]
          have hxX := hX'X (hmem s hs).2.1
          have hset : A''.filter (fun s' => ∀ q' ∈ insert p R', q' < p →
              s' ≡ s [MOD q' ^ ℓ q']) = C (s % N') := by
            ext s'
            rw [mem_filter]
            constructor
            · rintro ⟨hs', hagree⟩
              have := hold_c s' hs' s hs
                (fun q' hq' => hagree q' (mem_insert_of_mem hq') (hR'lt q' hq'))
              rw [← this]
              exact (hmem s' hs').2.2
            · intro hs'
              have hs'x := (hC _ hxX).2 s' hs'
              refine ⟨hmem' _ (hmem s hs).2.1 s' hs', fun q' hq' hlt' => ?_⟩
              rcases mem_insert.1 hq' with hq'p | hq'
              · rw [hq'p] at hlt'
                exact absurd hlt' (lt_irrefl _)
              · have hq'P := hR'P' hq'
                have h1 := hmodq q' hq'P _ le_rfl s'
                rw [hs'x.2] at h1
                exact h1.trans (hmodq q' hq'P _ le_rfl s).symm
          rw [hset]
          refine spr_of_fib (fun y hy z hz hyz => ?_) (hfib _ hxX)
          have hy' := (hC _ hxX).2 y hy
          have hz' := (hC _ hxX).2 z hz
          exact hinjs y hy'.1 z hz'.1 (hy'.2.trans hz'.2.symm) hyz
        · simp only [(hR'lt q hq).ne, ↓reduceIte]
          have hset : A''.filter (fun s' => ∀ q' ∈ insert p R', q' < q →
              s' ≡ s [MOD q' ^ ℓ q']) =
              A''.filter (fun s' => ∀ q' ∈ R', q' < q → s' ≡ s [MOD q' ^ ℓ q']) := by
            refine filter_congr (fun s' _ => ?_)
            constructor
            · intro h q' hq' hlt'
              exact h q' (mem_insert_of_mem hq') hlt'
            · intro h q' hq' hlt'
              rcases mem_insert.1 hq' with hq'p | hq'
              · rw [hq'p] at hlt'
                exact absurd (hlt'.trans (hR'lt q hq)) (lt_irrefl _)
              · exact h q' hq' hlt'
          rw [hset]
          exact hold_d q hq s hs
      · rw [insert_sdiff_insert, sdiff_insert_of_notMem hpP', hprod]
        calc (A.card : ℝ) * (((∏ q ∈ P' \ R', q ^ ℓ q : ℕ) : ℝ)) ^ (δ / 2)
            ≤ (X.card * ((p : ℝ) ^ ℓ p) ^ (1 + δ / 8)) *
                (((∏ q ∈ P' \ R', q ^ ℓ q : ℕ) : ℝ)) ^ (δ / 2) :=
              mul_le_mul_of_nonneg_right hcountp (by positivity)
          _ = ((p : ℝ) ^ ℓ p) ^ (1 + δ / 8) *
                (X.card * (((∏ q ∈ P' \ R', q ^ ℓ q : ℕ) : ℝ)) ^ (δ / 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hcount' (by positivity)
    · -- `p` is discarded
      refine ⟨R', hR'P'.trans (subset_insert p P'), u', A'', hA''A, hA''ne, hu', hold_b, ?_,
        hold_d, ?_⟩
      · intro s hs s' hs' h
        have hx := hold_c s hs s' hs' h
        have h1 := hC1 _ (hX'X (hmem s hs).2.1)
        have hs1 := (hmem s hs).2.2
        have hs2 := (hmem s' hs').2.2
        rw [hx] at hs1 h1
        exact card_le_one.1 h1.le s hs1 s' hs2
      · have hpR' : p ∉ R' := fun h => hpP' (hR'P' h)
        rw [insert_sdiff_of_notMem _ hpR', prod_insert (fun h => hpP' (mem_sdiff.1 h).1),
          hprod, Nat.cast_mul, Nat.cast_pow, Real.mul_rpow hQ0 (Nat.cast_nonneg _)]
        calc (A.card : ℝ) * (((p : ℝ) ^ ℓ p) ^ (δ / 2) *
              (((∏ q ∈ P' \ R', q ^ ℓ q : ℕ) : ℝ)) ^ (δ / 2))
            = (A.card * ((p : ℝ) ^ ℓ p) ^ (δ / 2)) *
                (((∏ q ∈ P' \ R', q ^ ℓ q : ℕ) : ℝ)) ^ (δ / 2) := by ring
          _ ≤ (X.card * ((p : ℝ) ^ ℓ p) ^ (1 + δ / 8)) *
                (((∏ q ∈ P' \ R', q ^ ℓ q : ℕ) : ℝ)) ^ (δ / 2) :=
              mul_le_mul_of_nonneg_right hcountp (by positivity)
          _ = ((p : ℝ) ^ ℓ p) ^ (1 + δ / 8) *
                (X.card * (((∏ q ∈ P' \ R', q ^ ℓ q : ℕ) : ℝ)) ^ (δ / 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hcount' (by positivity)


theorem prod_orderEmbOfFin {M : Type*} [CommMonoid M] (R : Finset ℕ) (f : ℕ → M) :
    ∏ i, f (R.orderEmbOfFin rfl i) = ∏ q ∈ R, f q := by
  rw [← Finset.prod_coe_sort R f]
  exact Fintype.prod_equiv (R.orderIsoOfFin rfl).toEquiv _ _
    (fun i => by simp [Finset.coe_orderIsoOfFin_apply])

/-- Products of powers of distinct primes in `R` divide `z` if each factor does. -/
theorem prod_pow_dvd {R : Finset ℕ} (hR : ∀ q ∈ R, q.Prime) (e : ℕ → ℕ) {z : ℤ}
    (h : ∀ q ∈ R, ((q : ℤ) ^ e q) ∣ z) : ((∏ q ∈ R, q ^ e q : ℕ) : ℤ) ∣ z := by
  push_cast
  refine Finset.prod_dvd_of_coprime (fun q hq q' hq' hne => ?_) h
  have : Nat.Coprime (q ^ e q) (q' ^ e q') :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (hR q hq) (hR q' hq')).2 hne)
  have := Nat.isCoprime_iff_coprime.2 this
  push_cast at this
  exact this

theorem coprime_prod_erase {R : Finset ℕ} (hR : ∀ q ∈ R, q.Prime) (e : ℕ → ℕ) {q : ℕ}
    (hq : q ∈ R) : Nat.Coprime (∏ q' ∈ R.erase q, q' ^ e q') q := by
  refine Nat.Coprime.prod_left (fun q' hq' => ?_)
  refine Nat.Coprime.pow_left _ ((Nat.coprime_primes (hR q' (mem_of_mem_erase hq'))
    (hR q hq)).2 (ne_of_mem_erase hq'))

end ShortSums.TrimAux

namespace ShortSums

open TrimAux in
/-- **Lemma 11.** Let `0 < δ ≤ 1/12` and `B > 1` with `1 + log p ≤ p^{δ/8}` for every prime `p ∣ B`,
and let `S` be a set of residues below `B` with `log |S| ≥ (1 - δ/20) log B`. Then there are
`U > 0` and prime-power blocks of modulus `M` with `U M ∣ B` and `log M ≥ (log B)/4`, a residue
`a₀`, and `S' ⊆ S` in the class of `a₀` modulo `U`, such that the block coordinates of the
`(s - a₀)/U` with `s ∈ S'` have shape `SpreadAt δ` at each block, which is (13). -/
theorem trim (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 12) (B : ℕ) (hB : 1 < B)
    (hp : ∀ p ∈ B.primeFactors, 1 + Real.log p ≤ (p : ℝ) ^ (δ / 8))
    (S : Finset ℕ) (hSB : ∀ s ∈ S, s < B)
    (hS : (1 - δ / 20) * Real.log B ≤ Real.log S.card) :
    ∃ (U : ℕ) (bl : Blocks) (a₀ : ℤ), 0 < U ∧ U * bl.modulus ∣ B ∧
      Real.log B / 4 ≤ Real.log bl.modulus ∧
      ∃ S' ⊆ S, (∀ s ∈ S', (U : ℤ) ∣ (s : ℤ) - a₀) ∧
        HasShape (fun i T => SpreadAt δ (bl.p i) (bl.k i) T)
          (S'.image (fun s : ℕ => bl.coords (((s : ℤ) - a₀) / (U : ℤ)))) := by
  classical
  have hB0 : B ≠ 0 := by omega
  have hBprod : ∏ q ∈ B.primeFactors, q ^ B.factorization q = B :=
    (Nat.prod_primeFactors_pow_factorization hB0).symm
  have hlogB : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
  have hSpos : 0 < S.card := by
    by_contra h0
    have h0' : S.card = 0 := by omega
    rw [h0', Nat.cast_zero, Real.log_zero] at hS
    nlinarith
  have hPprime : ∀ q ∈ B.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  obtain ⟨R, hRP, u, S', hS'S, hS'ne, hu, hcong, -, hspr, hcount⟩ :=
    claim δ hδ B.factorization B.primeFactors
      (fun q hq => ⟨hPprime q hq, (hPprime q hq).factorization_pos_of_dvd hB0
        (Nat.dvd_of_mem_primeFactors hq), hp q hq⟩) S (card_pos.1 hSpos)
      (fun a ha a' ha' h => by
        rw [hBprod] at h
        unfold Nat.ModEq at h
        rwa [Nat.mod_eq_of_lt (hSB a ha), Nat.mod_eq_of_lt (hSB a' ha')] at h)
  rw [hBprod] at hcount
  have hRprime : ∀ q ∈ R, q.Prime := fun q hq => hPprime q (hRP hq)
  let bl : Blocks :=
    { r := R.card
      p := fun i => R.orderEmbOfFin rfl i
      k := fun i => B.factorization (R.orderEmbOfFin rfl i) - u (R.orderEmbOfFin rfl i)
      prime := fun i => hRprime _ (R.orderEmbOfFin_mem rfl i)
      mono := (R.orderEmbOfFin rfl).strictMono
      pos := fun i => by
        have h1 := hu _ (R.orderEmbOfFin_mem rfl i)
        have h2 := (hRprime _ (R.orderEmbOfFin_mem rfl i)).factorization_pos_of_dvd hB0
          (Nat.dvd_of_mem_primeFactors (hRP (R.orderEmbOfFin_mem rfl i)))
        omega }
  set U := ∏ q ∈ R, q ^ u q with hUdef
  set M := ∏ q ∈ R, q ^ (B.factorization q - u q) with hMdef
  set D := ∏ q ∈ B.primeFactors \ R, q ^ B.factorization q with hDdef
  have hmod : bl.modulus = M := prod_orderEmbOfFin R (fun q => q ^ (B.factorization q - u q))
  have hUM : U * M = ∏ q ∈ R, q ^ B.factorization q := by
    rw [hUdef, hMdef, ← prod_mul_distrib]
    refine prod_congr rfl (fun q hq => ?_)
    rw [← pow_add]
    congr 1
    have := hu q hq
    omega
  have hUMD : U * M * D = B := by
    rw [hUM, hDdef, mul_comm, prod_sdiff hRP, hBprod]
  have hUpos : 0 < U := prod_pos (fun q hq => pow_pos (hRprime q hq).pos _)
  have hMpos : 0 < M := prod_pos (fun q hq => pow_pos (hRprime q hq).pos _)
  have hDpos : 0 < D := by
    refine prod_pos (fun q hq => pow_pos (hPprime q (mem_sdiff.1 hq).1).pos _)
  have hUleM : U ≤ M := by
    refine prod_le_prod (fun q hq => Nat.pow_le_pow_right (hRprime q hq).pos ?_)
    have := hu q hq
    omega
  obtain ⟨a, ha⟩ := hS'ne
  have hdiv : ∀ s ∈ S', (U : ℤ) ∣ (s : ℤ) - (a : ℤ) := by
    intro s hs
    refine prod_pow_dvd hRprime u (fun q hq => ?_)
    have := (Nat.modEq_iff_dvd.1 (hcong q hq a ha s hs))
    push_cast at this
    exact this
  refine ⟨U, bl, (a : ℤ), hUpos, ?_, ?_, S', hS'S, hdiv, ?_⟩
  · rw [hmod, hUM]
    exact (prod_dvd_prod_of_subset _ _ _ hRP).trans (dvd_of_eq hBprod)
  · rw [hmod]
    -- logarithmic accounting
    have hc := hcount
    have hSr : (0 : ℝ) < S.card := by exact_mod_cast hSpos
    have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hlog := Real.log_le_log (by positivity) hc
    rw [Real.log_mul hSr.ne' (Real.rpow_pos_of_pos hDr _).ne', Real.log_rpow hDr,
      Real.log_rpow (Nat.cast_pos.2 (by omega))] at hlog
    have hBe : Real.log B = Real.log U + Real.log M + Real.log D := by
      rw [← hUMD]
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity)]
    have hUM' : Real.log U ≤ Real.log M :=
      Real.log_le_log (by exact_mod_cast hUpos) (by exact_mod_cast hUleM)
    have hD' : Real.log D ≤ 7 / 20 * Real.log B := by
      nlinarith
    nlinarith
  · have hUdec : ∀ q ∈ R, U = q ^ u q * ∏ q' ∈ R.erase q, q' ^ u q' :=
      fun q hq => (mul_prod_erase R (fun q => q ^ u q) hq).symm
    have hG : ∀ i' : Fin R.card, ∀ s₁ ∈ S', ∀ s₂ ∈ S',
        bl.coords (((s₁ : ℤ) - a) / (U : ℤ)) i' = bl.coords (((s₂ : ℤ) - a) / (U : ℤ)) i' ↔
        s₁ ≡ s₂ [MOD (R.orderEmbOfFin rfl i') ^ B.factorization (R.orderEmbOfFin rfl i')] := by
      intro i' s₁ hs₁ s₂ hs₂
      have hq := R.orderEmbOfFin_mem rfl i'
      have h1 := intCast_div_eq_iff (j := B.factorization (R.orderEmbOfFin rfl i') -
        u (R.orderEmbOfFin rfl i')) (hRprime _ hq).ne_zero (hUdec _ hq)
        (coprime_prod_erase hRprime u hq) (hdiv s₁ hs₁) (hdiv s₂ hs₂)
      rw [Nat.add_sub_cancel' (by have := hu _ hq; omega)] at h1
      exact h1
    refine hasShape_image _ S' _ ⟨a, ha⟩ (fun i s hs => ?_)
    have hqR := R.orderEmbOfFin_mem rfl i
    have hset : S'.filter (fun s' : ℕ => ∀ i' : Fin bl.r, i' < i →
        bl.coords (((s' : ℤ) - a) / (U : ℤ)) i' =
        bl.coords (((s : ℤ) - a) / (U : ℤ)) i') = S'.filter (fun s' : ℕ => ∀ q' ∈ R,
          q' < R.orderEmbOfFin rfl i → s' ≡ s [MOD q' ^ B.factorization q']) := by
      refine filter_congr (fun s' hs' => ?_)
      constructor
      · intro h q' hq' hlt
        have : q' ∈ Set.range (R.orderEmbOfFin rfl) := by
          rw [range_orderEmbOfFin]; exact hq'
        obtain ⟨i', rfl⟩ := this
        exact (hG i' s' hs' s hs).1 (h i' ((R.orderEmbOfFin rfl).lt_iff_lt.1 hlt))
      · intro h i' hi'
        exact (hG i' s' hs' s hs).2 (h _ (R.orderEmbOfFin_mem rfl i')
          ((R.orderEmbOfFin rfl).lt_iff_lt.2 hi'))
    show SpreadAt δ (bl.p i) (bl.k i) _
    rw [hset]
    exact spreadAt_of_spr (hRprime _ hqR) (by have := hu _ hqR; omega) (hUdec _ hqR)
      (coprime_prod_erase hRprime u hqR) (fun s' hs' => hdiv s' (mem_filter.1 hs').1)
      (hspr _ hqR s hs)

end ShortSums
