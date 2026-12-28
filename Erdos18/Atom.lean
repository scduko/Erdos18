/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Near

/-!
# The multipliers `C` of Lemma 9 and eq. (16)

`C` ranges over the products of `g = ⌈3 n^{1-β}⌉` distinct primes in `(n/3, n/2]`. For
`D = p^j ∣ n!` with `n^β ≤ p ≤ n/4`, each class modulo `D` has probability
`≤ p^{-1/3} D^{-β/6}`. If `D < n`: fix all but one prime (`O(L/D) ≤ D^{-1/2}`). If `D ≥ n`:
fix all but `r = ⌊log D / L⌋ ≤ j ≤ v_p(n!) ≤ g` primes; their products are distinct below
`n^r ≤ D`, so each class has probability `≤ C(J', r)^{-1}`, and `log C(J', r) ≥ (β/3) log D`,
`C(J', r) ≥ J' ≥ p^{2/3}`.
-/

@[expose] public section

open Finset Real

namespace ShortSums

/-- The number of primes in each multiplier. -/
noncomputable def gMult (n : ℕ) (β : ℝ) : ℕ := ⌈3 * (n : ℝ) ^ (1 - β)⌉₊

/-- The multipliers: products of `gMult n β` distinct primes in `(n/3, n/2]`. -/
noncomputable def multC (n : ℕ) (β : ℝ) : Finset ℕ :=
  ((primesIoc (n / 3) (n / 2)).powersetCard (gMult n β)).image (fun I => ∏ p ∈ I, p)

namespace AtomAux

theorem prod_inj {I₁ I₂ : Finset ℕ} (h₁ : ∀ q ∈ I₁, q.Prime) (h₂ : ∀ q ∈ I₂, q.Prime)
    (h : ∏ q ∈ I₁, q = ∏ q ∈ I₂, q) : I₁ = I₂ := by
  rw [← Nat.primeFactors_prod h₁, ← Nat.primeFactors_prod h₂, h]

theorem double_count {S : Finset ℕ} {g r : ℕ} (hr : r ≤ g) (hg : g ≤ S.card)
    (P : Finset ℕ → Prop) [DecidablePred P] (M : ℕ)
    (hM : ∀ I₀ ∈ S.powersetCard (g - r),
      ((S.powersetCard g).filter (fun I => I₀ ⊆ I ∧ P I)).card ≤ M) :
    ((S.powersetCard g).filter P).card * (S.card - (g - r)).choose r ≤
      S.card.choose g * M := by
  set F := (S.powersetCard g).filter P with hF
  set T := S.powersetCard (g - r) with hT
  have h1 : ∑ I ∈ F, (T.filter (fun I₀ => I₀ ⊆ I)).card = F.card * g.choose (g - r) := by
    refine Finset.sum_const_nat fun I hI => ?_
    have hI' := (mem_powersetCard.1 (mem_filter.1 hI).1)
    have : T.filter (fun I₀ => I₀ ⊆ I) = I.powersetCard (g - r) := by
      ext I₀
      simp only [hT, mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨-, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨h3.trans hI'.1, h2⟩, h3⟩
    rw [this, card_powersetCard, hI'.2]
  have h2 : ∑ I ∈ F, (T.filter (fun I₀ => I₀ ⊆ I)).card =
      ∑ I₀ ∈ T, (F.filter (fun I => I₀ ⊆ I)).card := by
    simp only [card_filter]
    exact sum_comm
  have h3 : ∑ I₀ ∈ T, (F.filter (fun I => I₀ ⊆ I)).card ≤ T.card * M := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun I₀ hI₀ => ?_
    refine le_trans (card_le_card fun I hI => ?_) (hM I₀ hI₀)
    simp only [hF, mem_filter] at hI ⊢
    exact ⟨hI.1.1, hI.2, hI.1.2⟩
  have h4 : F.card * g.choose (g - r) ≤ S.card.choose (g - r) * M := by
    rw [← h1, h2, ← card_powersetCard]
    exact h3
  have hchoose : S.card.choose g * g.choose (g - r) =
      S.card.choose (g - r) * (S.card - (g - r)).choose r := by
    rw [Nat.choose_mul (Nat.sub_le g r), Nat.sub_sub_self hr]
  have key : F.card * (S.card - (g - r)).choose r * S.card.choose (g - r) ≤
      S.card.choose g * M * S.card.choose (g - r) := by
    calc F.card * (S.card - (g - r)).choose r * S.card.choose (g - r)
        = F.card * (S.card.choose (g - r) * (S.card - (g - r)).choose r) := by ring
      _ = F.card * (S.card.choose g * g.choose (g - r)) := by rw [hchoose]
      _ = S.card.choose g * (F.card * g.choose (g - r)) := by ring
      _ ≤ S.card.choose g * (S.card.choose (g - r) * M) := Nat.mul_le_mul_left _ h4
      _ = S.card.choose g * M * S.card.choose (g - r) := by ring
  exact Nat.le_of_mul_le_mul_right key (Nat.choose_pos (by omega))

theorem ext_card_le {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {D B : ℕ}
    (hcop : ∀ q ∈ S, Nat.Coprime q D) (hB : ∀ q ∈ S, q ≤ B) {g r : ℕ} (hr : r ≤ g)
    (v : ZMod D) (I₀ : Finset ℕ) (hI₀ : I₀ ∈ S.powersetCard (g - r)) :
    ((S.powersetCard g).filter
      (fun I => I₀ ⊆ I ∧ ((∏ q ∈ I, q : ℕ) : ZMod D) = v)).card ≤ B ^ r / D + 1 := by
  set F := (S.powersetCard g).filter
    (fun I => I₀ ⊆ I ∧ ((∏ q ∈ I, q : ℕ) : ZMod D) = v) with hF
  have hI₀S := (mem_powersetCard.1 hI₀).1
  have hI₀c := (mem_powersetCard.1 hI₀).2
  have hu : IsUnit ((∏ q ∈ I₀, q : ℕ) : ZMod D) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.prod_left fun q hq => hcop q (hI₀S hq)
  have hmem : ∀ I ∈ F, I ⊆ S ∧ I.card = g ∧ I₀ ⊆ I ∧
      ((∏ q ∈ I, q : ℕ) : ZMod D) = v := by
    intro I hI
    rw [hF, mem_filter, mem_powersetCard] at hI
    exact ⟨hI.1.1, hI.1.2, hI.2.1, hI.2.2⟩
  have hle : ∀ I ∈ F, ∏ q ∈ I \ I₀, q ≤ B ^ r := by
    intro I hI
    obtain ⟨hIS, hIc, hI₀I, -⟩ := hmem I hI
    have hc : (I \ I₀).card = r := by rw [card_sdiff_of_subset hI₀I]; omega
    calc ∏ q ∈ I \ I₀, q ≤ B ^ (I \ I₀).card :=
          prod_le_pow_card _ _ _ fun q hq => hB q (hIS (sdiff_subset hq))
      _ = B ^ r := by rw [hc]
  have hres : ∀ I₁ ∈ F, ∀ I₂ ∈ F,
      (∏ q ∈ I₁ \ I₀, q) % D = (∏ q ∈ I₂ \ I₀, q) % D := by
    intro I₁ h₁ I₂ h₂
    obtain ⟨-, -, hs₁, hv₁⟩ := hmem I₁ h₁
    obtain ⟨-, -, hs₂, hv₂⟩ := hmem I₂ h₂
    rw [← prod_sdiff hs₁, Nat.cast_mul] at hv₁
    rw [← prod_sdiff hs₂, Nat.cast_mul] at hv₂
    have := hu.mul_left_inj.1 (hv₁.trans hv₂.symm)
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  calc F.card ≤ (range (B ^ r / D + 1)).card := by
        refine card_le_card_of_injOn (fun I => (∏ q ∈ I \ I₀, q) / D) ?_ ?_
        · intro I hI
          simp only [coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (hle I hI))
        · intro I₁ h₁ I₂ h₂ heq
          simp only at heq
          have ha : ∏ q ∈ I₁ \ I₀, q = ∏ q ∈ I₂ \ I₀, q := by
            rw [← Nat.div_add_mod (∏ q ∈ I₁ \ I₀, q) D, ← Nat.div_add_mod (∏ q ∈ I₂ \ I₀, q) D,
              heq, hres I₁ h₁ I₂ h₂]
          have := prod_inj (fun q hq => hS q ((hmem I₁ h₁).1 (sdiff_subset hq)))
            (fun q hq => hS q ((hmem I₂ h₂).1 (sdiff_subset hq))) ha
          rw [← sdiff_union_of_subset (hmem I₁ h₁).2.2.1,
            ← sdiff_union_of_subset (hmem I₂ h₂).2.2.1, this]
    _ = B ^ r / D + 1 := card_range _

theorem count_le {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {D B : ℕ}
    (hcop : ∀ q ∈ S, Nat.Coprime q D) (hB : ∀ q ∈ S, q ≤ B) {g r : ℕ} (hr : r ≤ g)
    (hg : g ≤ S.card) (v : ZMod D) :
    ((S.powersetCard g).filter (fun I => ((∏ q ∈ I, q : ℕ) : ZMod D) = v)).card *
      (S.card - (g - r)).choose r ≤ S.card.choose g * (B ^ r / D + 1) :=
  double_count hr hg _ _ fun I₀ hI₀ => ext_card_le hS hcop hB hr v I₀ hI₀

theorem card_multC (n : ℕ) (β : ℝ) :
    (multC n β).card = (primesIoc (n / 3) (n / 2)).card.choose (gMult n β) := by
  unfold multC
  rw [card_image_of_injOn, card_powersetCard]
  intro I₁ hI₁ I₂ hI₂ h
  have hp : ∀ I ∈ (primesIoc (n / 3) (n / 2)).powersetCard (gMult n β), ∀ q ∈ I, q.Prime :=
    fun I hI q hq => (mem_primesIoc.1 ((mem_powersetCard.1 hI).1 hq)).2.2
  exact prod_inj (hp _ (mem_coe.1 hI₁)) (hp _ (mem_coe.1 hI₂)) h

theorem multC_filter_card_le (n : ℕ) (β : ℝ) (D : ℕ) (v : ZMod D) :
    ((multC n β).filter (fun c : ℕ => (c : ZMod D) = v)).card ≤
      (((primesIoc (n / 3) (n / 2)).powersetCard (gMult n β)).filter
        (fun I => ((∏ q ∈ I, q : ℕ) : ZMod D) = v)).card := by
  unfold multC
  rw [filter_image]
  exact card_image_le

theorem floor_third (n : ℕ) : ⌊(1 / 3 : ℝ) * n⌋₊ = n / 3 := by
  rw [show (1 / 3 : ℝ) * n = (n : ℝ) / (3 : ℕ) by push_cast; ring]
  exact Nat.floor_div_eq_div n 3

theorem setup : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ β : ℝ,
    Real.log n ^ (-(1 / 3 : ℝ)) ≤ β → β ≤ 1 →
    2 ≤ n ∧ 8 ≤ Real.log n ∧ 192 * Real.log n ≤ (n : ℝ) ^ (β / 3) ∧
    ((n : ℝ) ^ (β / 3)) ^ 3 = (n : ℝ) ^ β ∧ (n : ℝ) ^ (β / 3) ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧
    1 ≤ gMult n β ∧ 2 * gMult n β ≤ (primesIoc (n / 3) (n / 2)).card ∧
    3 * (n : ℝ) / ((n : ℝ) ^ (β / 3)) ^ 3 ≤ gMult n β ∧
    (gMult n β : ℝ) ≤ 4 * n / ((n : ℝ) ^ (β / 3)) ^ 3 ∧
    (n : ℝ) / (48 * Real.log n) ≤
      (((primesIoc (n / 3) (n / 2)).card - (gMult n β - 1) : ℕ) : ℝ) ∧
    (gMult n β : ℝ) * Real.log n ≤ n / 10 ^ 8 := by
  obtain ⟨X₁, hX₁⟩ := eventually_card_primesIoc_ge (1 / 3) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨max X₁ ⌈Real.exp 31104⌉₊, fun n hn β hβ hβ1 => ?_⟩
  have hn1 : X₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : Real.exp 31104 ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn2
  have hL : (31104 : ℝ) ≤ Real.log n := (Real.le_log_iff_exp_le hnpos).2 hn2
  have hn31 : (31105 : ℝ) ≤ n := le_trans (by linarith [Real.add_one_le_exp 31104]) hn2
  have h2n : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hn1r : (1 : ℝ) ≤ n := by linarith
  set L := Real.log n with hLdef
  have hL0 : 0 < L := by linarith
  set Z := (n : ℝ) ^ (β / 3) with hZdef
  -- `Z ≥ 192 L`
  set y := L ^ (1 / 3 : ℝ) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hL0 _
  have hy3 : y ^ 3 = L := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hβy : y⁻¹ ≤ β := by rwa [Real.rpow_neg hL0.le] at hβ
  have hLβ : y ^ 2 ≤ L * β := by
    have : L * y⁻¹ = y ^ 2 := by rw [← hy3]; field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left hβy hL0.le
  have hZexp : Z = Real.exp (L * (β / 3)) := Real.rpow_def_of_pos hnpos _
  have hZ' : L ^ 2 / 162 ≤ Z := by
    rw [hZexp]
    have h := Real.pow_div_factorial_le_exp (x := y ^ 2 / 3) (by positivity) 3
    calc L ^ 2 / 162 = (y ^ 2 / 3) ^ 3 / (Nat.factorial 3 : ℝ) := by
          rw [← hy3]; simp [Nat.factorial]; ring
      _ ≤ Real.exp (y ^ 2 / 3) := h
      _ ≤ Real.exp (L * (β / 3)) := Real.exp_le_exp.2 (by linarith)
  have hZL : 192 * L ≤ Z := by nlinarith
  have hZ1 : 1 ≤ Z := by nlinarith
  have hZ3 : Z ^ 3 = (n : ℝ) ^ β := by
    rw [hZdef, ← Real.rpow_mul_natCast hnpos.le]; norm_num
  have hZN : Z ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1r (by linarith)
  have hZ3n : Z ^ 3 ≤ n := by
    rw [hZ3]
    calc (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1r hβ1
      _ = n := Real.rpow_one _
  have hZ3pos : 0 < Z ^ 3 := by positivity
  have hZZ3 : Z ≤ Z ^ 3 := le_self_pow₀ hZ1 (by norm_num)
  have hnZ : 1 ≤ (n : ℝ) / Z ^ 3 := (one_le_div hZ3pos).2 hZ3n
  have h1β : (n : ℝ) ^ (1 - β) = n / Z ^ 3 := by
    rw [Real.rpow_sub hnpos, Real.rpow_one, hZ3]
  -- `g`
  set g := gMult n β with hgdef
  have hg3 : 3 * (n : ℝ) / Z ^ 3 ≤ g := by
    have := Nat.le_ceil (3 * (n : ℝ) ^ (1 - β))
    rw [h1β] at this
    rw [hgdef, gMult, h1β, mul_div_assoc]
    exact this
  have hg4 : (g : ℝ) ≤ 4 * n / Z ^ 3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * (n : ℝ) ^ (1 - β) by positivity)
    rw [hgdef, gMult]
    rw [h1β] at this ⊢
    rw [mul_div_assoc]
    linarith
  have hg1 : 1 ≤ g := by
    have : (1 : ℝ) ≤ g := by rw [mul_div_assoc] at hg3; linarith
    exact_mod_cast this
  -- `J`
  set J := (primesIoc (n / 3) (n / 2)).card with hJdef
  have hJ : (n : ℝ) / (24 * L) ≤ J := by
    have h := hX₁ n hn1
    rw [floor_third, floor_half] at h
    convert h using 1
    ring
  have hgJ' : 2 * (g : ℝ) ≤ n / (24 * L) := by
    have h8 : 4 * (n : ℝ) / Z ^ 3 * 2 = 8 * n / Z ^ 3 := by ring
    calc 2 * (g : ℝ) ≤ 8 * n / Z ^ 3 := by linarith
      _ ≤ 8 * n / (192 * L) := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith)
      _ = n / (24 * L) := by field_simp; ring
  have h2g : 2 * g ≤ J := by exact_mod_cast hgJ'.trans hJ
  have hA : (n : ℝ) / (48 * L) ≤ ((J - (g - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hg1]
    have : (n : ℝ) / (48 * L) = (n / (24 * L)) / 2 := by field_simp; ring
    push_cast
    linarith
  have hgL : (g : ℝ) * L ≤ n / 10 ^ 8 := by
    have h192 : (192 * L) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by positivity) hZL 3
    have hZ3L : 4 * 10 ^ 8 * L ≤ Z ^ 3 := by nlinarith
    calc (g : ℝ) * L ≤ 4 * n / Z ^ 3 * L := mul_le_mul_of_nonneg_right hg4 hL0.le
      _ = 4 * L * n / Z ^ 3 := by ring
      _ ≤ 4 * L * n / (4 * 10 ^ 8 * L) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hZ3L
      _ = n / 10 ^ 8 := by field_simp
  exact ⟨h2n, by linarith, hZL, hZ3, hZN, hg1, h2g, hg3, hg4, hA, hgL⟩

/-- The case `D < n`: one free prime. -/
theorem case_small {n p j cnt A C M : ℕ} {L Z β : ℝ} (hn : 0 < n) (hL0 : 0 < L)
    (hZ1 : 1 ≤ Z) (hZL : 192 * L ≤ Z) (hpZ : Z ^ 3 ≤ p) (hp2 : 2 ≤ p) (hj : 1 ≤ j)
    (hβ1 : β ≤ 1) (hAR : (n : ℝ) / (48 * L) ≤ A) (h1 : cnt * A ≤ C * M)
    (hMD : M * p ^ j ≤ 2 * n) (hM : 0 < M) :
    (cnt : ℝ) * ((p : ℝ) ^ (1 / 3 : ℝ) * ((p : ℝ) ^ j) ^ (β / 6)) ≤ C := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  set D := (p : ℝ) ^ j with hD
  have hDR : (1 : ℝ) ≤ D := one_le_pow₀ (by linarith)
  have hpD : (p : ℝ) ≤ D := le_self_pow₀ (by linarith) (by omega)
  have hMR : (M : ℝ) * D ≤ 2 * n := by rw [hD]; exact_mod_cast hMD
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1R : (cnt : ℝ) * A ≤ C * M := by exact_mod_cast h1
  have hcnt0 : (0 : ℝ) ≤ cnt := Nat.cast_nonneg _
  set a := (p : ℝ) ^ (1 / 3 : ℝ) with ha
  set b := D ^ (β / 6) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hab : a * b ≤ Real.sqrt D := by
    have ha' : a ≤ D ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by linarith) hpD (by norm_num)
    have hb' : b ≤ D ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hDR (by linarith)
    calc a * b ≤ D ^ (1 / 3 : ℝ) * D ^ (1 / 6 : ℝ) :=
          mul_le_mul ha' hb' hb0.le (by positivity)
      _ = Real.sqrt D := by
          rw [← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]; norm_num
  have hsq : 96 * L ≤ Real.sqrt D := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    have h23 : Z ^ 2 ≤ Z ^ 3 := pow_le_pow_right₀ hZ1 (by norm_num)
    have h192 : (192 * L) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (by positivity) hZL 2
    nlinarith
  have hsD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt D := by nlinarith
  have hWM : a * b * M ≤ A := by
    have h2 : a * b * M * Real.sqrt D ≤ A * Real.sqrt D := by
      calc a * b * M * Real.sqrt D ≤ Real.sqrt D * M * Real.sqrt D := by gcongr
        _ = (Real.sqrt D * Real.sqrt D) * M := by ring
        _ = M * D := by rw [hsD, mul_comm]
        _ ≤ 2 * n := hMR
        _ = n / (48 * L) * (96 * L) := by field_simp; ring
        _ ≤ A * Real.sqrt D := mul_le_mul hAR hsq (by positivity) (by positivity)
    exact le_of_mul_le_mul_right h2 hs0
  have : (cnt : ℝ) * (a * b) * M ≤ C * M := by
    calc (cnt : ℝ) * (a * b) * M = cnt * (a * b * M) := by ring
      _ ≤ cnt * A := mul_le_mul_of_nonneg_left hWM hcnt0
      _ ≤ C * M := h1R
  exact le_of_mul_le_mul_right this hM0

/-- `r ≤ j ≤ v_p(n!) ≤ n / (p - 1) ≤ g`. -/
theorem r_le_g {n p j r g : ℕ} {Z : ℝ} (hp : p.Prime) (hn : 1 < n) (hpn : p ≤ n)
    (hdvd : p ^ j ∣ n.factorial) (hnr : n ^ r ≤ p ^ j) (hZ1 : 1 ≤ Z) (hpZ : Z ^ 3 ≤ p)
    (hg3 : 3 * (n : ℝ) / Z ^ 3 ≤ g) : r ≤ g := by
  have hrj : r ≤ j := by
    have : n ^ r ≤ n ^ j := hnr.trans (Nat.pow_le_pow_left hpn j)
    exact (Nat.pow_le_pow_iff_right hn).1 this
  have hjf : j ≤ (n.factorial).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).1 hdvd
  have hfac := Nat.factorization_factorial_le_div_pred hp n
  have hpg : n / (p - 1) ≤ g := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp1 : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    have h := (Nat.cast_div_le : ((n / (p - 1) : ℕ) : ℝ) ≤ n / ((p - 1 : ℕ) : ℝ))
    rw [hp1] at h
    have : (n : ℝ) / (p - 1) ≤ 3 * n / Z ^ 3 := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hpZ hnpos.le,
        mul_le_mul_of_nonneg_left hpR hnpos.le]
    exact_mod_cast h.trans (this.trans hg3)
  omega

/-- `C(J - (g - r), r) ≥ ((J - g + 1) / r) ^ r ≥ (Z ^ 2) ^ r`. -/
theorem choose_ge {J g r : ℕ} {Z : ℝ} (hr1 : 1 ≤ r) (hrg : r ≤ g) (hgJ : g ≤ J)
    (hAr : Z ^ 2 * r ≤ ((J - (g - 1) : ℕ) : ℝ)) :
    (Z ^ 2) ^ r ≤ (((J - (g - r)).choose r : ℕ) : ℝ) := by
  have hpc := Nat.pow_le_choose (α := ℝ) r (J - (g - r))
  have hAeq : J - (g - r) + 1 - r = J - (g - 1) := by omega
  rw [hAeq] at hpc
  have hfr : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  calc (Z ^ 2) ^ r ≤ (((J - (g - 1) : ℕ) : ℝ) / r) ^ r :=
        pow_le_pow_left₀ (by positivity) (by rw [le_div_iff₀ hr0]; exact hAr) r
    _ = ((J - (g - 1) : ℕ) : ℝ) ^ r / (r : ℝ) ^ r := div_pow _ _ _
    _ ≤ ((J - (g - 1) : ℕ) : ℝ) ^ r / r.factorial :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfr
    _ ≤ _ := hpc

/-- `p ^ {1/3} ≤ n ^ {1/3}`, `n^{1/3} ≥ 48 L`, so `p ^ {2/3} ≤ n / (48 L)`. -/
theorem p_part {n p : ℕ} {L A : ℝ} (hn : 0 < n) (hpn : p ≤ n) (hL0 : 0 < L)
    (hN : 48 * L ≤ (n : ℝ) ^ (1 / 3 : ℝ)) (hAR : (n : ℝ) / (48 * L) ≤ A) :
    ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ A := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  set N3 := (n : ℝ) ^ (1 / 3 : ℝ) with hN3def
  have hN3 : N3 ^ 3 = n := by
    rw [hN3def, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
  have haN : (p : ℝ) ^ (1 / 3 : ℝ) ≤ N3 :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hpn' (by norm_num)
  calc ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ N3 ^ 2 := pow_le_pow_left₀ (by positivity) haN 2
    _ ≤ N3 ^ 3 / (48 * L) := by
        rw [le_div_iff₀ (by positivity)]
        have : 0 ≤ N3 ^ 2 := by positivity
        nlinarith
    _ = n / (48 * L) := by rw [hN3]
    _ ≤ A := hAR

/-- `D ^ {β/6} ≤ (n ^ {2r}) ^ {β/6} = Z ^ r`. -/
theorem D_part {n p j r : ℕ} {β : ℝ} (hn : 0 < n) (hβ0 : 0 ≤ β) (hr1 : 1 ≤ r)
    (hDr : p ^ j < n ^ (r + 1)) :
    ((p : ℝ) ^ j) ^ (β / 6) ≤ ((n : ℝ) ^ (β / 3)) ^ r := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hDn2 : (p : ℝ) ^ j ≤ (n : ℝ) ^ (2 * r) := by
    have : p ^ j ≤ n ^ (2 * r) :=
      hDr.le.trans (Nat.pow_le_pow_right hn (by omega))
    exact_mod_cast this
  calc ((p : ℝ) ^ j) ^ (β / 6) ≤ ((n : ℝ) ^ (2 * r)) ^ (β / 6) :=
        Real.rpow_le_rpow (by positivity) hDn2 (by linarith)
    _ = ((n : ℝ) ^ (β / 3)) ^ r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hnpos.le]
        congr 1; push_cast; ring

/-- Geometric mean of the two bounds. -/
theorem case_large {cnt A B C : ℕ} {a b : ℝ} (ha2 : a ^ 2 ≤ A) (hb2 : b ^ 2 ≤ B)
    (h1 : cnt * A ≤ C) (h2 : cnt * B ≤ C) :
    (cnt : ℝ) * (a * b) ≤ C := by
  have h1R : (cnt : ℝ) * A ≤ C := by exact_mod_cast h1
  have h2R : (cnt : ℝ) * B ≤ C := by exact_mod_cast h2
  have hc0 : (0 : ℝ) ≤ cnt := Nat.cast_nonneg _
  have hsq : ((cnt : ℝ) * (a * b)) ^ 2 ≤ (C : ℝ) ^ 2 := by
    calc ((cnt : ℝ) * (a * b)) ^ 2 = ((cnt : ℝ) * a ^ 2) * ((cnt : ℝ) * b ^ 2) := by ring
      _ ≤ ((cnt : ℝ) * A) * ((cnt : ℝ) * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha2 hc0) (mul_le_mul_of_nonneg_left hb2 hc0)
            (by positivity) (by positivity)
      _ ≤ (C : ℝ) * C := mul_le_mul h1R h2R (by positivity) (Nat.cast_nonneg _)
      _ = (C : ℝ) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg _) hsq

end AtomAux

/-- For large `n` and `L^{-1/3} ≤ β ≤ 1`, the set of multipliers `multC n β` is nonempty. -/
theorem card_multC_pos : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ β : ℝ,
    Real.log n ^ (-(1 / 3 : ℝ)) ≤ β → β ≤ 1 → (multC n β).Nonempty := by
  obtain ⟨n₀, hn₀⟩ := AtomAux.setup
  refine ⟨n₀, fun n hn β hβ hβ1 => ?_⟩
  obtain ⟨-, -, -, -, -, -, h2g, -⟩ := hn₀ n hn β hβ hβ1
  exact (powersetCard_nonempty.2 (by omega)).image _

/-- For large `n` and `L^{-1/3} ≤ β ≤ 1`, every multiplier `c ∈ multC n β` has `log c ≤ T/100`. -/
theorem multC_le : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ β : ℝ,
    Real.log n ^ (-(1 / 3 : ℝ)) ≤ β → β ≤ 1 → ∀ c ∈ multC n β,
      Real.log c ≤ bigT n / 100 := by
  obtain ⟨n₀, hn₀⟩ := AtomAux.setup
  refine ⟨n₀, fun n hn β hβ hβ1 c hc => ?_⟩
  obtain ⟨h2n, -, -, -, -, -, -, -, -, -, hgL⟩ := hn₀ n hn β hβ hβ1
  unfold multC at hc
  obtain ⟨I, hI, rfl⟩ := mem_image.1 hc
  obtain ⟨hIS, hIc⟩ := mem_powersetCard.1 hI
  have hpos : 0 < ∏ q ∈ I, q := prod_pos fun q hq => (mem_primesIoc.1 (hIS hq)).2.2.pos
  have hle : ∏ q ∈ I, q ≤ n ^ gMult n β := by
    rw [← hIc]
    exact prod_le_pow_card _ _ _ fun q hq =>
      le_trans (mem_primesIoc.1 (hIS hq)).2.1 (Nat.div_le_self _ _)
  calc Real.log ((∏ q ∈ I, q : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ gMult n β) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    _ = gMult n β * Real.log n := Real.log_pow _ _
    _ ≤ n / 10 ^ 8 := hgL
    _ = bigT n / 100 := by unfold bigT; ring

/-- Eq. (16). -/
theorem atom : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ β : ℝ,
    Real.log n ^ (-(1 / 3 : ℝ)) ≤ β → β ≤ 1 → ∀ p j : ℕ, p.Prime → (n : ℝ) ^ β ≤ p →
    p ≤ n / 4 → 1 ≤ j → p ^ j ∣ n.factorial → ∀ v : ZMod (p ^ j),
      ((((multC n β).filter (fun c : ℕ => (c : ZMod (p ^ j)) = v)).card : ℕ) : ℝ) ≤
        (p : ℝ) ^ (-(1 / 3 : ℝ)) * ((p : ℝ) ^ j) ^ (-(β / 6)) * (multC n β).card := by
  obtain ⟨n₀, hn₀⟩ := AtomAux.setup
  refine ⟨n₀, fun n hn β hβ hβ1 p j hp hpβ hpn hj hdvd v => ?_⟩
  obtain ⟨h2n, hL8, hZL, hZ3, hZN, hg1, h2g, hg3, hg4, hA, -⟩ := hn₀ n hn β hβ hβ1
  have hfilt := AtomAux.multC_filter_card_le n β (p ^ j) v
  rw [AtomAux.card_multC]
  set S := primesIoc (n / 3) (n / 2) with hS
  set g := gMult n β with hg
  set L := Real.log n with hL
  set Z := (n : ℝ) ^ (β / 3) with hZ
  set J := S.card with hJ
  set C := J.choose g with hC
  set cnt := ((S.powersetCard g).filter
    (fun I => ((∏ q ∈ I, q : ℕ) : ZMod (p ^ j)) = v)).card with hcnt
  have hSprime : ∀ q ∈ S, q.Prime := fun q hq => (mem_primesIoc.1 hq).2.2
  have hSle : ∀ q ∈ S, q ≤ n / 2 := fun q hq => (mem_primesIoc.1 hq).2.1
  have hcop : ∀ q ∈ S, Nat.Coprime q (p ^ j) := by
    intro q hq
    have h := mem_primesIoc.1 hq
    have hne : q ≠ p := by omega
    exact Nat.Coprime.pow_right j ((Nat.coprime_primes h.2.2 hp).2 hne)
  have hgJ : g ≤ J := by omega
  have hL0 : 0 < L := by linarith
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hZ1 : 1 ≤ Z := by nlinarith
  have hpZ : Z ^ 3 ≤ p := hZ3 ▸ hpβ
  have hβ0 : 0 ≤ β := by
    have : 0 < L ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hL0 _
    linarith
  suffices hmain : (cnt : ℝ) * ((p : ℝ) ^ (1 / 3 : ℝ) * ((p : ℝ) ^ j) ^ (β / 6)) ≤ C by
    have h1 : ((((multC n β).filter (fun c : ℕ => (c : ZMod (p ^ j)) = v)).card : ℕ) : ℝ) ≤
        cnt := by exact_mod_cast hfilt
    have hp0 : (0 : ℝ) ≤ p := by linarith
    have ha0 : 0 < (p : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hb0 : 0 < ((p : ℝ) ^ j) ^ (β / 6) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg hp0, Real.rpow_neg (by positivity)]
    refine h1.trans ?_
    rw [← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hmain
  have h1 : cnt * (J - (g - 1)) ≤ C * (n / 2 / p ^ j + 1) := by
    have := AtomAux.count_le hSprime hcop hSle (r := 1) hg1 hgJ v
    rwa [Nat.choose_one_right, pow_one] at this
  by_cases hDn : p ^ j < n
  · refine AtomAux.case_small (by omega) hL0 hZ1 hZL hpZ hp.two_le hj hβ1 hA h1 ?_
      (Nat.succ_pos _)
    have := Nat.div_mul_le_self (n / 2) (p ^ j)
    rw [add_mul, one_mul]; omega
  · push Not at hDn
    have hD0 : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hn1' : 1 < n := by omega
    have hr1 : 1 ≤ Nat.log n (p ^ j) := Nat.log_pos hn1' hDn
    have hnr : n ^ Nat.log n (p ^ j) ≤ p ^ j := Nat.pow_log_le_self n hD0
    have hDr : p ^ j < n ^ (Nat.log n (p ^ j) + 1) := Nat.lt_pow_succ_log_self hn1' _
    have hrg : Nat.log n (p ^ j) ≤ g :=
      AtomAux.r_le_g hp hn1' (by omega) hdvd hnr hZ1 hpZ hg3
    have hzr : (n / 2) ^ Nat.log n (p ^ j) / p ^ j = 0 := by
      apply Nat.div_eq_of_lt
      calc (n / 2) ^ Nat.log n (p ^ j) < n ^ Nat.log n (p ^ j) :=
            Nat.pow_lt_pow_left (by omega) (by omega)
        _ ≤ p ^ j := hnr
    have h2 := AtomAux.count_le hSprime hcop hSle hrg hgJ v
    rw [Nat.div_eq_of_lt (by omega : n / 2 < p ^ j), zero_add, mul_one] at h1
    rw [hzr, zero_add, mul_one] at h2
    have hAr : Z ^ 2 * (Nat.log n (p ^ j) : ℕ) ≤ ((J - (g - 1) : ℕ) : ℝ) := by
      have hrR : (Nat.log n (p ^ j) : ℝ) ≤ g := by exact_mod_cast hrg
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      calc Z ^ 2 * (Nat.log n (p ^ j) : ℕ) ≤ Z ^ 2 * (4 * n / Z ^ 3) :=
            mul_le_mul_of_nonneg_left (hrR.trans hg4) (by positivity)
        _ = 4 * n / Z := by field_simp
        _ ≤ 4 * n / (192 * L) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hZL
        _ = n / (48 * L) := by field_simp; ring
        _ ≤ _ := hA
    refine AtomAux.case_large
      (AtomAux.p_part (by omega) (by omega) hL0 (by linarith) hA) ?_ h1 h2
    calc (((p : ℝ) ^ j) ^ (β / 6)) ^ 2 ≤ (Z ^ Nat.log n (p ^ j)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (AtomAux.D_part (by omega) hβ0 hr1 hDr) 2
      _ = (Z ^ 2) ^ Nat.log n (p ^ j) := by ring
      _ ≤ _ := AtomAux.choose_ge hr1 hrg hgJ hAr

end ShortSums
