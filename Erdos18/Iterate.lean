/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Defs

/-!
# The refined potential argument (proof of Lemma 3 in the paper)

At each step the active coordinates `S` are those with accumulated weight below `3L`. A new
summand adds weight in `[0, L]` at each coordinate and at least `(r/2) log (J / (2 K r))` in total
on `S`, where `r = |S| ≤ k ≤ J / (8K)`. With `v = ∑_{j ∈ S} (1 - W_j / (4L))` we have
`r/4 < v ≤ r` and `v - v' ≥ v log (J / (2 K v)) / (8 L)` (the function `x log (J/(2Kx))` increases
on `(0, J/(8K)]`). Hence:
* `v` decreases by the factor `1 - log 4 / (8L)`, so after `O(L log (2/η))` steps `r ≤ η k`;
* with `ζ = log (J / (2 K v))`, `ζ' - ζ ≥ ζ / (8L)` and `ζ < log J` while `S ≠ ∅`, so all
  coordinates are done after `1 + 9 L log (log J / log (J / (2 K k)))` steps.
-/

@[expose] public section

open Finset

namespace ShortSums

namespace IterateAux

/-- The active coordinates: accumulated weight below `3 L`. -/
noncomputable def act (L : ℝ) {k : ℕ} (V : Fin k → ℝ) : Finset (Fin k) := {j | V j < 3 * L}

/-- One term of the potential. -/
noncomputable def g (L t : ℝ) : ℝ := if t < 3 * L then 1 - t / (4 * L) else 0

/-- The potential. -/
noncomputable def pot (L : ℝ) {k : ℕ} (V : Fin k → ℝ) : ℝ := ∑ j, g L (V j)

theorem g_nonneg {L : ℝ} (hL : 0 < L) (t : ℝ) : 0 ≤ g L t := by
  unfold g
  split_ifs with h
  · rw [sub_nonneg, div_le_one (by positivity)]; linarith
  · exact le_rfl

theorem g_le {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    g L t ≤ if t < 3 * L then 1 else 0 := by
  unfold g
  split_ifs with h
  · have : 0 ≤ t / (4 * L) := by positivity
    linarith
  · exact le_rfl

theorem le_four_g {L : ℝ} (hL : 0 < L) (t : ℝ) :
    (if t < 3 * L then 1 else 0) ≤ 4 * g L t := by
  unfold g
  split_ifs with h
  · have : t / (4 * L) ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · simp

theorem g_step {L : ℝ} (hL : 0 < L) (t : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδL : δ ≤ L) :
    g L (t + δ) ≤ g L t - if t < 3 * L then δ / (4 * L) else 0 := by
  unfold g
  by_cases h : t < 3 * L
  · rw [ite_eq_left h, ite_eq_left h]
    split_ifs with h'
    · rw [add_div]; linarith
    · have : (t + δ) / (4 * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      rw [add_div] at this
      linarith
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by linarith)]
    simp

theorem one_quarter_lt_pot {L : ℝ} (hL : 0 < L) {k : ℕ} {V : Fin k → ℝ}
    (h : (act L V).Nonempty) : 1 / 4 < pot L V := by
  obtain ⟨j, hj⟩ := h
  have hj' : V j < 3 * L := by simpa [act] using hj
  have h1 : 1 / 4 < g L (V j) := by
    rw [g, ite_eq_left hj', lt_sub_comm, div_lt_iff₀ (by positivity)]
    linarith
  exact h1.trans_le (single_le_sum (fun i _ => g_nonneg hL (V i)) (mem_univ j))

theorem pot_le_card {L : ℝ} (hL : 0 < L) {k : ℕ} {V : Fin k → ℝ} (hV : ∀ j, 0 ≤ V j) :
    pot L V ≤ (act L V).card := by
  unfold pot act
  rw [← sum_boole]
  exact sum_le_sum fun j _ => g_le hL (hV j)

theorem card_le_four_pot {L : ℝ} (hL : 0 < L) {k : ℕ} (V : Fin k → ℝ) :
    ((act L V).card : ℝ) ≤ 4 * pot L V := by
  unfold pot act
  rw [← sum_boole, mul_sum]
  exact sum_le_sum fun j _ => le_four_g hL (V j)

theorem pot_nonneg {L : ℝ} (hL : 0 < L) {k : ℕ} (V : Fin k → ℝ) : 0 ≤ pot L V :=
  sum_nonneg fun j _ => g_nonneg hL (V j)

theorem pot_step {L : ℝ} (hL : 0 < L) {k : ℕ} (V δ : Fin k → ℝ) (hδ0 : ∀ j, 0 ≤ δ j)
    (hδL : ∀ j, δ j ≤ L) :
    pot L (V + δ) ≤ pot L V - (∑ j ∈ act L V, δ j) / (4 * L) := by
  unfold pot act
  rw [sum_div, sum_filter, ← sum_sub_distrib]
  exact sum_le_sum fun j _ => g_step hL (V j) (hδ0 j) (hδL j)

theorem pot_zero {L : ℝ} (hL : 0 < L) (k : ℕ) : pot L (0 : Fin k → ℝ) = k := by
  unfold pot g
  simp [show (0 : ℝ) < 3 * L by linarith]

theorem one_lt_log_four : 1 < Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]; linarith [Real.log_two_gt_d9]

/-- `x ↦ x log (J / (2 K x))` is increasing on `(0, J / (8K)]`. -/
theorem mul_log_mono {K J a b : ℝ} (hK : 0 < K) (ha : 0 < a) (hab : a ≤ b)
    (hbJ : 8 * K * b ≤ J) :
    a * Real.log (J / (2 * K * a)) ≤ b * Real.log (J / (2 * K * b)) := by
  have hb : 0 < b := ha.trans_le hab
  have hJ : 0 < J := by
    have : 0 < 8 * K * b := by positivity
    linarith
  have e : Real.log (J / (2 * K * a)) = Real.log (J / (2 * K * b)) + Real.log (b / a) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h4 : Real.log 4 ≤ Real.log (J / (2 * K * b)) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hl4 := one_lt_log_four
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : a * Real.log (b / a) ≤ b - a := by
    calc a * Real.log (b / a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left hlog ha.le
      _ = b - a := by field_simp
  rw [e]
  nlinarith

theorem card_act_le {L : ℝ} {k : ℕ} (V : Fin k → ℝ) : ((act L V).card : ℝ) ≤ k := by
  have := card_le_univ (act L V)
  rw [Fintype.card_fin] at this
  exact_mod_cast this

/-- One step, crude form: the potential decreases by the factor `1 - log 4 / (8L)`. -/
theorem pot_step_partial {k : ℕ} {L J K : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hkJ : 8 * K * k ≤ J) (V δ : Fin k → ℝ) (hV : ∀ j, 0 ≤ V j) (hδ0 : ∀ j, 0 ≤ δ j)
    (hδL : ∀ j, δ j ≤ L)
    (hsum : (act L V).Nonempty → ((act L V).card : ℝ) / 2 *
      Real.log (J / (2 * K * (act L V).card)) ≤ ∑ j ∈ act L V, δ j) :
    pot L (V + δ) ≤ (1 - Real.log 4 / (8 * L)) * pot L V := by
  have hL0 : 0 < L := by linarith
  have h1 := pot_step hL0 V δ hδ0 hδL
  have hl4 := one_lt_log_four
  suffices h : pot L V * Real.log 4 / 2 ≤ ∑ j ∈ act L V, δ j by
    refine h1.trans ?_
    rw [show (1 - Real.log 4 / (8 * L)) * pot L V =
      pot L V - pot L V * Real.log 4 / 2 / (4 * L) by field_simp; ring]
    exact sub_le_sub_left (div_le_div_of_nonneg_right h (by positivity)) _
  rcases (act L V).eq_empty_or_nonempty with h | h
  · have := pot_le_card hL0 hV
    rw [h, card_empty, Nat.cast_zero] at this
    rw [h, sum_empty]
    nlinarith [pot_nonneg hL0 V]
  · refine le_trans ?_ (hsum h)
    have hr : (1 : ℝ) ≤ (act L V).card := by exact_mod_cast h.card_pos
    have hrk := card_act_le (L := L) V
    have hlog : Real.log 4 ≤ Real.log (J / (2 * K * (act L V).card)) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by positivity)]; nlinarith)
    have hp := pot_le_card hL0 hV
    have hp0 := pot_nonneg hL0 V
    nlinarith

/-- One step, refined form. -/
theorem pot_step_full {k : ℕ} {L J K : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hkJ : 8 * K * k ≤ J) (V δ : Fin k → ℝ) (hV : ∀ j, 0 ≤ V j) (hδ0 : ∀ j, 0 ≤ δ j)
    (hδL : ∀ j, δ j ≤ L) (hne : (act L V).Nonempty)
    (hsum : ((act L V).card : ℝ) / 2 *
      Real.log (J / (2 * K * (act L V).card)) ≤ ∑ j ∈ act L V, δ j) :
    pot L (V + δ) ≤ pot L V - pot L V * Real.log (J / (2 * K * pot L V)) / (8 * L) := by
  have hL0 : 0 < L := by linarith
  have h1 := pot_step hL0 V δ hδ0 hδL
  have hrk := card_act_le (L := L) V
  have hp := pot_le_card hL0 hV
  have hp0 := one_quarter_lt_pot hL0 hne
  have hmono := mul_log_mono (J := J) (by linarith : 0 < K) (by linarith : 0 < pot L V) hp
    (by nlinarith)
  refine h1.trans (sub_le_sub_left ?_ _)
  rw [show pot L V * Real.log (J / (2 * K * pot L V)) / (8 * L) =
    pot L V * Real.log (J / (2 * K * pot L V)) / 2 / (4 * L) by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The arithmetic of the partial version: `k θ^N ≤ η k / 4` once `13 L log (2/η) < N + 1`. -/
theorem final_arith_partial {k : ℕ} {L η : ℝ} (hL : 1 ≤ L) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    {N : ℕ} (hN : 13 * L * Real.log (2 / η) < N + 1) :
    (k : ℝ) * (1 - Real.log 4 / (8 * L)) ^ N ≤ η * k / 4 := by
  have hL0 : 0 < L := by linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  norm_num at hl2 hl2'
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  set c := Real.log 4 / (8 * L) with hc
  have hc0 : 0 ≤ c := by rw [hc, h4]; positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; linarith
  have hθ : (1 - c) ^ N ≤ Real.exp (-(N * c)) := by
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) N
  have ht : Real.log (2 / η) = Real.log 2 - Real.log η := Real.log_div (by norm_num) hη.ne'
  have ht4 : 2 * Real.log 2 ≤ Real.log (2 / η) := by
    rw [← h4]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη]; linarith)
  have hη4 : Real.log (η / 4) = Real.log η - 2 * Real.log 2 := by
    rw [Real.log_div hη.ne' (by norm_num), h4]
  set t := Real.log (2 / η) with htdef
  have key : 4 * L * (Real.log 2 + t) ≤ N * Real.log 2 := by
    have h1 : (13 * L * t - 1) * Real.log 2 ≤ N * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : L * (2 * Real.log 2) * (13 * Real.log 2 - 4) ≤ L * t * (13 * Real.log 2 - 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht4 hL0.le) (by linarith)
    nlinarith
  have hexp : Real.exp (-(N * c)) ≤ η / 4 := by
    rw [← Real.exp_log (show 0 < η / 4 by positivity), Real.exp_le_exp, hη4]
    have : (N : ℝ) * c = N * Real.log 2 / (4 * L) := by
      rw [hc, h4]; field_simp; ring
    rw [this, neg_le, le_div_iff₀ (by positivity)]
    have e : -(Real.log η - 2 * Real.log 2) * (4 * L) = 4 * L * (Real.log 2 + t) := by
      rw [ht]; ring
    linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc (k : ℝ) * (1 - c) ^ N ≤ k * (η / 4) := mul_le_mul_of_nonneg_left (hθ.trans hexp) hk
    _ = η * k / 4 := by ring

/-- `1/(9L) ≤ log (1 + 1/(8L))`. -/
theorem inv_nine_le_log {L : ℝ} (hL : 1 ≤ L) : 1 / (9 * L) ≤ Real.log (1 + 1 / (8 * L)) := by
  have hL0 : 0 < L := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [show 1 - (1 + 1 / (8 * L))⁻¹ = 1 / (8 * L + 1) by field_simp; ring]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

section Iter

variable {k : ℕ} (F : (Fin k → ℝ) → Fin k → ℝ)

/-- The weights after `m` steps of `V ↦ V + F V`, starting from `0`. -/
noncomputable def W (m : ℕ) : Fin k → ℝ := (fun V => V + F V)^[m] 0

theorem W_zero : W F 0 = 0 := rfl

theorem W_succ (m : ℕ) : W F (m + 1) = W F m + F (W F m) :=
  Function.iterate_succ_apply' (fun V => V + F V) m 0

theorem W_nonneg (hF0 : ∀ V j, 0 ≤ F V j) (m : ℕ) (j : Fin k) : 0 ≤ W F m j := by
  induction m with
  | zero => simp [W_zero]
  | succ m ih => rw [W_succ, Pi.add_apply]; exact add_nonneg ih (hF0 _ j)

theorem W_sum (m : ℕ) (j : Fin k) : W F m j = ∑ i : Fin m, F (W F i) j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F (W F i) j)]
  induction m with
  | zero => simp [W_zero]
  | succ m ih => rw [W_succ, Pi.add_apply, ih, sum_range_succ]

end Iter

/-- A choice of `d` for every `S`, good when `S` is nonempty. -/
theorem exists_pick {k : ℕ} (hk : 1 ≤ k) {L J K : ℝ} {D : Type*}
    {good : Finset (Fin k) → D → Prop} {w : D → Fin k → ℝ}
    (hstep : ∀ S : Finset (Fin k), S.Nonempty → ∃ d, good S d ∧ (∀ j, 0 ≤ w d j ∧ w d j ≤ L) ∧
      (S.card : ℝ) / 2 * Real.log (J / (2 * K * S.card)) ≤ ∑ j ∈ S, w d j) :
    ∃ pick : Finset (Fin k) → D, (∀ S, S.Nonempty → good S (pick S) ∧
      (S.card : ℝ) / 2 * Real.log (J / (2 * K * S.card)) ≤ ∑ j ∈ S, w (pick S) j) ∧
      ∀ S j, 0 ≤ w (pick S) j ∧ w (pick S) j ≤ L := by
  classical
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  refine ⟨fun S => if h : S.Nonempty then Classical.choose (hstep S h)
    else Classical.choose (hstep univ hne), ?_, ?_⟩
  · intro S h
    have := Classical.choose_spec (hstep S h)
    simp only [dite_eq_left h]
    exact ⟨this.1, this.2.2⟩
  · intro S j
    by_cases h : S.Nonempty
    · simp only [dite_eq_left h]
      exact (Classical.choose_spec (hstep S h)).2.1 j
    · simp only [dite_eq_right h]
      exact (Classical.choose_spec (hstep univ hne)).2.1 j

/-- The crude decay of the potential along the iteration. -/
theorem pot_W_le {k : ℕ} {L J K : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hkJ : 8 * K * k ≤ J)
    (F : (Fin k → ℝ) → Fin k → ℝ) (hF0 : ∀ V j, 0 ≤ F V j) (hFL : ∀ V j, F V j ≤ L)
    (hFsum : ∀ V, (act L V).Nonempty → ((act L V).card : ℝ) / 2 *
      Real.log (J / (2 * K * (act L V).card)) ≤ ∑ j ∈ act L V, F V j) (m : ℕ) :
    pot L (W F m) ≤ k * (1 - Real.log 4 / (8 * L)) ^ m := by
  have hL0 : 0 < L := by linarith
  have hθ : 0 ≤ 1 - Real.log 4 / (8 * L) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    have : Real.log 4 < 4 - 1 := by
      have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num) (by norm_num)
      linarith
    linarith
  induction m with
  | zero => simp [W_zero, pot_zero hL0]
  | succ m ih =>
    rw [W_succ]
    refine (pot_step_partial hL hK hkJ (W F m) (F (W F m)) (W_nonneg F hF0 m) (hF0 _) (hFL _)
      (hFsum _)).trans ?_
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hθ]

/-- The full process, with `ζ < log M` while some coordinate is active. -/
theorem iterate_full_gen {k : ℕ} (hk : 1 ≤ k) (L J K M : ℝ) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hkJ : 8 * K * k ≤ J) (hM : 2 * J / K ≤ M)
    {D : Type*} (good : Finset (Fin k) → D → Prop) (w : D → Fin k → ℝ)
    (hstep : ∀ S : Finset (Fin k), S.Nonempty → ∃ d, good S d ∧ (∀ j, 0 ≤ w d j ∧ w d j ≤ L) ∧
      (S.card : ℝ) / 2 * Real.log (J / (2 * K * S.card)) ≤ ∑ j ∈ S, w d j) :
    ∃ s : ℕ, 1 ≤ s ∧
      (s : ℝ) ≤ 1 + 9 * L * Real.log (Real.log M / Real.log (J / (2 * K * k))) ∧
      ∃ (S : Fin s → Finset (Fin k)) (d : Fin s → D),
        (∀ i, good (S i) (d i)) ∧ ∀ j, 3 * L ≤ ∑ i, w (d i) j := by
  classical
  obtain ⟨pick, pick_spec, pick_w⟩ := exists_pick (J := J) (K := K) hk hstep
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set F : (Fin k → ℝ) → Fin k → ℝ := fun V => w (pick (act L V)) with hF
  have hF0 : ∀ V j, 0 ≤ F V j := fun V j => (pick_w _ j).1
  have hFL : ∀ V j, F V j ≤ L := fun V j => (pick_w _ j).2
  have hFsum : ∀ V, (act L V).Nonempty → ((act L V).card : ℝ) / 2 *
      Real.log (J / (2 * K * (act L V).card)) ≤ ∑ j ∈ act L V, F V j :=
    fun V h => (pick_spec _ h).2
  have hpot := pot_W_le hL hK hkJ F hF0 hFL hFsum
  have hl4 := one_lt_log_four
  -- termination
  have hex : ∃ m, act L (W F m) = ∅ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (4 * k) by positivity)
      (show 1 - Real.log 4 / (8 * L) < 1 by
        have : 0 < Real.log 4 / (8 * L) := by positivity
        linarith)
    by_contra h
    push Not at h
    have h1 := one_quarter_lt_pot hL0 (h n)
    have h2 := mul_lt_mul_of_pos_left hn (show (0 : ℝ) < k by positivity)
    rw [show (k : ℝ) * (1 / (4 * k)) = 1 / 4 by field_simp] at h2
    linarith [hpot n]
  set s := Nat.find hex with hs
  have hact : ∀ i, i < s → (act L (W F i)).Nonempty :=
    fun i hi => nonempty_iff_ne_empty.2 (Nat.find_min hex hi)
  have hs0 : s ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hs, h0] at this
    have hm : (⟨0, hk⟩ : Fin k) ∈ act L (W F 0) := by
      simp [act, W_zero, show (0 : ℝ) < 3 * L by linarith]
    rw [this] at hm
    exact notMem_empty _ hm
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hs0
  -- the potential `ζ = log (J / (2 K v))`
  set Z : ℕ → ℝ := fun i => Real.log (J / (2 * K * pot L (W F i))) with hZ
  have hJ : 0 < J := by nlinarith
  have hZ0 : Z 0 = Real.log (J / (2 * K * k)) := by simp [hZ, W_zero, pot_zero hL0]
  have hZ0pos : Real.log 4 ≤ Z 0 := by
    rw [hZ0]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hgrow : ∀ i, i < s → Z 0 * (1 + 1 / (8 * L)) ^ i ≤ Z i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have hp := one_quarter_lt_pot hL0 (hact i (by omega))
      have hp' := one_quarter_lt_pot hL0 (hact (i + 1) hi)
      have hstp := pot_step_full hL hK hkJ (W F i) (F (W F i)) (W_nonneg F hF0 i) (hF0 _)
        (hFL _) (hact i (by omega)) (hFsum _ (hact i (by omega)))
      rw [← W_succ] at hstp
      set p := pot L (W F i) with hpdef
      set p' := pot L (W F (i + 1)) with hp'def
      have hZi : Z i = Real.log (J / (2 * K * p)) := rfl
      have hZi' : Z (i + 1) = Z i + Real.log (p / p') := by
        simp only [hZ]
        rw [← hpdef, ← hp'def, ← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      have h1 : 1 - (p / p')⁻¹ ≤ Real.log (p / p') :=
        Real.one_sub_inv_le_log_of_pos (by positivity)
      have h2 : p' / p ≤ 1 - Z i / (8 * L) := by
        rw [div_le_iff₀ (by linarith)]
        rw [hZi]
        linarith [show p - p * Real.log (J / (2 * K * p)) / (8 * L) =
          (1 - Real.log (J / (2 * K * p)) / (8 * L)) * p by ring]
      rw [inv_div] at h1
      have h3 : Z i * (1 + 1 / (8 * L)) ≤ Z (i + 1) := by
        rw [hZi']
        have : Z i * (1 + 1 / (8 * L)) = Z i + Z i / (8 * L) := by ring
        linarith
      refine le_trans ?_ h3
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih (by positivity)
  -- `ζ < log M` at the last active step
  have hlast : Z m < Real.log M := by
    have hp := one_quarter_lt_pot hL0 (hact m (by omega))
    refine Real.log_lt_log (by positivity) ?_
    refine lt_of_lt_of_le ?_ hM
    rw [div_lt_div_iff₀ (by positivity) hK0]
    nlinarith [mul_lt_mul_of_pos_left hp (mul_pos hJ hK0)]
  have hg := (hgrow m (by omega)).trans_lt hlast
  have hZ0' : 0 < Z 0 := by linarith
  have hlogM : 0 < Real.log M := by
    have : Z 0 ≤ Z 0 * (1 + 1 / (8 * L)) ^ m :=
      le_mul_of_one_le_right hZ0'.le (one_le_pow₀ (by
        have : 0 ≤ 1 / (8 * L) := by positivity
        linarith))
    linarith
  have hlg := Real.log_lt_log (by positivity) hg
  rw [Real.log_mul hZ0'.ne' (by positivity), Real.log_pow] at hlg
  have h9 := inv_nine_le_log hL
  refine ⟨s, by omega, ?_, fun i => act L (W F i), fun i => pick (act L (W F i)),
    fun i => (pick_spec _ (hact i i.2)).1, ?_⟩
  · rw [hm, Nat.cast_add, Nat.cast_one, ← hZ0, Real.log_div hlogM.ne' hZ0'.ne', add_comm]
    suffices (m : ℝ) ≤ 9 * L * (Real.log (Real.log M) - Real.log (Z 0)) by linarith
    have hmm : (m : ℝ) * (1 / (9 * L)) ≤ m * Real.log (1 + 1 / (8 * L)) :=
      mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg m)
    rw [mul_one_div, div_le_iff₀ (by positivity)] at hmm
    nlinarith
  · intro j
    have hdone := Nat.find_spec hex
    have hj : j ∉ act L (W F s) := by rw [hs, hdone]; exact notMem_empty j
    have hj' : 3 * L ≤ W F s j := by simpa [act] using hj
    rwa [W_sum] at hj'

end IterateAux

/-- Full version (first assertion of Lemma 3): every coordinate reaches weight `3L`. (The
hypothesis `2 ≤ K` gives `J / (2 K v) < J` whenever `v > 1/4`; for `K = 1` the conclusion can
fail, see BLUEPRINT.md.) -/
theorem iterate_full {k : ℕ} (hk : 1 ≤ k) (L J K : ℝ) (hL : 1 ≤ L) (hK : 2 ≤ K)
    (hkJ : 8 * K * k ≤ J)
    {D : Type*} (good : Finset (Fin k) → D → Prop) (w : D → Fin k → ℝ)
    (hstep : ∀ S : Finset (Fin k), S.Nonempty → ∃ d, good S d ∧ (∀ j, 0 ≤ w d j ∧ w d j ≤ L) ∧
      (S.card : ℝ) / 2 * Real.log (J / (2 * K * S.card)) ≤ ∑ j ∈ S, w d j) :
    ∃ s : ℕ, 1 ≤ s ∧
      (s : ℝ) ≤ 1 + 9 * L * Real.log (Real.log J / Real.log (J / (2 * K * k))) ∧
      ∃ (S : Fin s → Finset (Fin k)) (d : Fin s → D),
        (∀ i, good (S i) (d i)) ∧ ∀ j, 3 * L ≤ ∑ i, w (d i) j := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJ : 0 ≤ J := by nlinarith
  refine IterateAux.iterate_full_gen hk L J K J hL (by linarith) hkJ ?_ good w hstep
  rw [div_le_iff₀ (by linarith)]
  nlinarith

open IterateAux in
/-- Partial version: all but `η k` coordinates reach weight `3L`. -/
theorem iterate_partial {k : ℕ} (hk : 1 ≤ k) (L J K : ℝ) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hkJ : 8 * K * k ≤ J)
    {D : Type*} (good : Finset (Fin k) → D → Prop) (w : D → Fin k → ℝ)
    (hstep : ∀ S : Finset (Fin k), S.Nonempty → ∃ d, good S d ∧ (∀ j, 0 ≤ w d j ∧ w d j ≤ L) ∧
      (S.card : ℝ) / 2 * Real.log (J / (2 * K * S.card)) ≤ ∑ j ∈ S, w d j)
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ s : ℕ, (s : ℝ) ≤ 13 * L * Real.log (2 / η) ∧
      ∃ (S : Fin s → Finset (Fin k)) (d : Fin s → D), (∀ i, good (S i) (d i)) ∧
        ∃ R : Finset (Fin k), ((Rᶜ).card : ℝ) ≤ η * k ∧ ∀ j ∈ R, 3 * L ≤ ∑ i, w (d i) j := by
  classical
  obtain ⟨pick, pick_spec, pick_w⟩ := exists_pick (J := J) (K := K) hk hstep
  have hL0 : 0 < L := by linarith
  set F : (Fin k → ℝ) → Fin k → ℝ := fun V => w (pick (act L V)) with hF
  have hF0 : ∀ V j, 0 ≤ F V j := fun V j => (pick_w _ j).1
  have hpot := pot_W_le hL hK hkJ F hF0 (fun V j => (pick_w _ j).2) (fun V h => (pick_spec _ h).2)
  have hex : ∃ m, pot L (W F m) ≤ η * k / 4 :=
    ⟨_, (hpot _).trans (final_arith_partial hL hη hη' (Nat.lt_floor_add_one _))⟩
  have hlog : 0 ≤ Real.log (2 / η) :=
    Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  refine ⟨Nat.find hex, ?_, fun i => act L (W F i), fun i => pick (act L (W F i)), ?_,
    (act L (W F (Nat.find hex)))ᶜ, ?_, ?_⟩
  · exact (Nat.cast_le.2 (Nat.find_min' hex
      ((hpot _).trans (final_arith_partial hL hη hη' (Nat.lt_floor_add_one _))))).trans
      (Nat.floor_le (by positivity))
  · intro i
    refine (pick_spec _ ?_).1
    have h1 := not_le.1 (Nat.find_min hex i.2)
    rcases (act L (W F i)).eq_empty_or_nonempty with h | h
    · have := pot_le_card hL0 (W_nonneg F hF0 i)
      rw [h, card_empty, Nat.cast_zero] at this
      have : 0 ≤ η * k / 4 := by positivity
      linarith
    · exact h
  · rw [compl_compl]
    have := card_le_four_pot hL0 (W F (Nat.find hex))
    have := Nat.find_spec hex
    linarith
  · intro j hj
    rw [mem_compl] at hj
    have hj' : 3 * L ≤ W F (Nat.find hex) j := by simpa [act] using hj
    rwa [W_sum] at hj'

end ShortSums
