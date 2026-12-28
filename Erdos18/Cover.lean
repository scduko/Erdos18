/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.CoverStep
public import Erdos18.Iterate
public import Erdos18.Hybrid
public import Erdos18.Fourier

/-!
# The covering lemma (Lemma 3 of the paper)

One family of sums `∑_i t_i c_i X_i` (`X_i ∈ E_i ⊆ A_{S_i}`) represents more than half the
residues modulo `M' = ∏_{j ∈ R} q_j`, either with `R` everything (for `K ≥ 2`) and
`s ≤ 1 + 9 L log (log J / log (J/(2Kk)))`, or with `|Rᶜ| ≤ η k` and `s ≤ 13 L log (2/η)`
(`L = log n`, `J = |auxPrimes x|`). Two families with disjoint primes `t` then represent every
residue (eq. (5)).

Proof: `iterate_full`/`iterate_partial` with the gain `CoverHyp.exists_good_summand`; for the
partial modulus, project each `E_i` onto the retained coordinates (`exists_proj_realizes`); then
`hybrid` with `Γ_i = t_i C`, `avg_tvExcess_le` with `ρ = K/q_j` (`CoverHyp.cap`), and
`W_j ≥ 3 log n`, which gives `H_{q_j} ≤ q_j e^{-W_j} ≤ n^{-2}`.
-/

@[expose] public section

open Finset

namespace ShortSums

variable {k x n K : ℕ} {q : Fin k → ℕ} {C : Finset ℕ}

namespace CoverAux

/-- `min 1 (K / b) ≤ (wt K b)⁻¹`. -/
theorem min_le_inv_wt {K b : ℕ} : min 1 ((K : ℝ) / b) ≤ (wt K b)⁻¹ := by
  unfold wt
  rcases le_total ((b : ℝ) / K) 1 with h | h
  · rw [max_eq_left h, inv_one]; exact min_le_left _ _
  · rw [max_eq_right h, inv_div]; exact min_le_right _ _

/-- The numerical bound behind the Fourier estimate at one coordinate. -/
theorem sqrt_bound_le {s' K : ℕ} {qj nr : ℝ} (hK : 1 ≤ K) (hn : 1 ≤ nr) (hqn : qj ≤ nr)
    (hq0 : 0 < qj) (bb : Fin (s' + 1) → ℕ) (hb : ∀ i, 1 ≤ bb i)
    (hW : 3 * Real.log nr ≤ ∑ i, Real.log (wt K (bb i))) :
    √((qj / bb 0) * ∏ i : Fin s', min 1 (qj * ((K : ℝ) / qj) / bb i.succ)) ≤ 1 / nr := by
  have hw : ∀ i, 1 ≤ wt K (bb i) := fun i => le_max_left _ _
  have hwpos : ∀ i, 0 < wt K (bb i) := fun i => one_pos.trans_le (hw i)
  have hnpos : 0 < nr := one_pos.trans_le hn
  have hprod : nr ^ 3 ≤ ∏ i, wt K (bb i) := by
    have hpos : 0 < ∏ i, wt K (bb i) := prod_pos fun i _ => hwpos i
    rw [← Real.log_le_log_iff (by positivity) hpos,
      Real.log_prod (fun i _ => (hwpos i).ne'), Real.log_pow]
    push_cast; linarith
  have hb0 : (0 : ℝ) < bb 0 := by exact_mod_cast hb 0
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h0 : qj / bb 0 ≤ qj * (wt K (bb 0))⁻¹ := by
    rw [div_eq_mul_inv]
    gcongr
    · exact hwpos 0
    · exact max_le (by exact_mod_cast hb 0) (div_le_self (Nat.cast_nonneg _) hK')
  have h1 : ∏ i : Fin s', min 1 (qj * ((K : ℝ) / qj) / bb i.succ) ≤
      ∏ i : Fin s', (wt K (bb i.succ))⁻¹ := by
    refine prod_le_prod₀ (fun i _ => le_min zero_le_one (by positivity)) (fun i _ => ?_)
    rw [mul_div_cancel₀ _ hq0.ne']
    exact min_le_inv_wt
  have h2 : (qj / bb 0) * ∏ i : Fin s', min 1 (qj * ((K : ℝ) / qj) / bb i.succ) ≤
      (1 / nr) ^ 2 := by
    calc _ ≤ (qj * (wt K (bb 0))⁻¹) * ∏ i : Fin s', (wt K (bb i.succ))⁻¹ :=
          mul_le_mul h0 h1 (prod_nonneg fun i _ => le_min zero_le_one (by positivity))
            (by have := hwpos 0; positivity)
      _ = qj * (∏ i, wt K (bb i))⁻¹ := by
          rw [Fin.prod_univ_succ, mul_inv, mul_assoc, prod_inv_distrib]
      _ ≤ nr * (nr ^ 3)⁻¹ := by
          have : 0 < ∏ i, wt K (bb i) := prod_pos fun i _ => hwpos i
          gcongr
      _ = (1 / nr) ^ 2 := by field_simp
  exact Real.sqrt_le_iff.2 ⟨by positivity, h2⟩

/-- With no retained coordinates, the family `{0}` works. -/
theorem sig_empty (T : Finset ℕ) (s B : ℕ) :
    ∃ Sig : Finset ℕ, (∀ z ∈ Sig, ShortSum x q T s B z) ∧
      (∏ j ∈ (∅ : Finset (Fin k)), q j) <
        2 * (Sig.image (fun z : ℕ => (z : ZMod (∏ j ∈ (∅ : Finset (Fin k)), q j)))).card := by
  refine ⟨{0}, fun z hz => ?_, ?_⟩
  · rw [mem_singleton] at hz
    subst hz
    exact ⟨∅, by simp, by simp, by simp⟩
  · rw [image_singleton, card_singleton]; norm_num

open HybridAux in
/-- Given good summands whose weights reach `3 log n` on `R`, and admissible primes `T`, one
family of sums represents more than half of the residues modulo `∏_{j ∈ R} q j`. -/
theorem core (hq : CoverHyp x n K q C) {s : ℕ} (S : Fin s → Finset (Fin k))
    (b : Fin s → Fin k → ℕ) (E : Fin s → Finset ((j : Fin k) → ZMod (q j)))
    (hgood : ∀ i, Good q (auxPrimes x) (S i) (b i) (E i)) (R : Finset (Fin k))
    (hW : ∀ j ∈ R, 3 * Real.log n ≤ ∑ i, Real.log (wt K (b i j)))
    (T : Finset ℕ) (hT : ∀ t ∈ T, DistPrime x q t) (hsT : s ≤ T.card) :
    ∃ Sig : Finset ℕ, (∀ z ∈ Sig, ShortSum x q T s (2 * x * n * ∏ j, q j) z) ∧
      (∏ j ∈ R, q j) < 2 * (Sig.image (fun z : ℕ => (z : ZMod (∏ j ∈ R, q j)))).card := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · exact sig_empty T s _
  have hn160 : 160 ≤ n := hq.large.trans hq.le_n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := by
    rcases s with _ | s'
    · have := hW j₀ hj₀
      simp only [univ_eq_empty, sum_empty] at this
      linarith
    · exact ⟨s', rfl⟩
  -- the primes `t i`
  set t : Fin (s' + 1) → ℕ := fun i => T.orderEmbOfFin rfl (Fin.castLE hsT i) with htdef
  have ht_mem : ∀ i, t i ∈ T := fun i => T.orderEmbOfFin_mem rfl _
  have ht_inj : Function.Injective t := fun a c h =>
    Fin.castLE_injective hsT ((T.orderEmbOfFin rfl).injective h)
  have ht : ∀ i, DistPrime x q (t i) := fun i => hT _ (ht_mem i)
  -- the retained coordinates
  set r := R.card with hr
  set e : Fin r ↪o Fin k := R.orderEmbOfFin rfl with he
  set q' : Fin r → ℕ := fun j => q (e j) with hq'
  have : ∀ j, NeZero (q' j) := fun j => ⟨(hq.prime _).ne_zero⟩
  have hproj : ∀ i, ∃ E' ⊆ E i, Realizes (fun j => b i (e j))
      (E'.image (fun X : (j : Fin k) → ZMod (q j) => fun j => X (e j))) := fun i =>
    exists_proj_realizes (hgood i).2.1 e e.strictMono
  choose E' hE'E hF using hproj
  set F : Fin (s' + 1) → Finset ((j : Fin r) → ZMod (q' j)) :=
    fun i => (E' i).image (fun X j => X (e j)) with hFdef
  -- the multipliers
  set Γ : Fin (s' + 1) → Finset ℤ := fun i => C.image (fun c => ((t i * c : ℕ) : ℤ)) with hΓ
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hq.C_nonempty.card_pos
  have hΓne : ∀ i, (Γ i).Nonempty := fun i => hq.C_nonempty.image _
  have hΓcard : ∀ i, (Γ i).card = C.card := fun i => by
    refine card_image_of_injective _ fun a₁ a₂ h => ?_
    have h' : t i * a₁ = t i * a₂ := by exact_mod_cast h
    exact Nat.eq_of_mul_eq_mul_left (ht i).1.pos h'
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hq.one_le_K
  have hβ : ∀ j (U : Fin (s' + 1) → Finset (ZMod (q' j))), (∀ i, (U i).card = b i (e j)) →
      avg (Fintype.piFinset Γ) (fun c => tvExcess (q' j) c U) ≤ 1 / n := by
    intro j U hU
    have : Fact (q' j).Prime := ⟨hq.prime _⟩
    have hqpos : (0 : ℝ) < q' j := by exact_mod_cast (hq.prime (e j)).pos
    have hUne : ∀ i, (U i).Nonempty := fun i => by
      rw [← card_pos, hU]; exact ((hgood i).2.2.2.1 (e j)).1
    refine (avg_tvExcess_le (q' j) U hUne Γ hΓne ?_ (fun _ => (K : ℝ) / q' j) ?_).trans ?_
    · intro γ hγ
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hγ
      rw [Int.cast_natCast]
      exact hq.cast_ne_zero (ht 0) ha (e j)
    · intro i v
      rw [hΓcard]
      have hsub : (Γ i).filter (fun γ : ℤ => (γ : ZMod (q' j)) = v) ⊆
          (C.filter (fun c : ℕ => ((t i * c : ℕ) : ZMod (q (e j))) = v)).image
            (fun c => ((t i * c : ℕ) : ℤ)) := by
        intro γ hγ
        obtain ⟨hγ, hγv⟩ := mem_filter.1 hγ
        obtain ⟨c, hc, rfl⟩ := mem_image.1 hγ
        rw [Int.cast_natCast] at hγv
        exact mem_image.2 ⟨c, mem_filter.2 ⟨hc, hγv⟩, rfl⟩
      have h1 := (card_le_card hsub).trans card_image_le
      have h2 := hq.cap (ht i) (e j) v
      have h1' : (((Γ i).filter (fun γ : ℤ => (γ : ZMod (q' j)) = v)).card : ℝ) ≤
          (C.filter (fun c : ℕ => ((t i * c : ℕ) : ZMod (q (e j))) = v)).card := by
        exact_mod_cast h1
      have h2' : (q (e j) : ℝ) * (C.filter (fun c : ℕ => ((t i * c : ℕ) : ZMod (q (e j))) = v)).card
          ≤ K * C.card := by exact_mod_cast h2
      refine h1'.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hqpos]
      linarith
    · simp only [hU]
      have hqn : ((q' j : ℕ) : ℝ) ≤ n := by exact_mod_cast hq.upper (e j)
      exact sqrt_bound_le hq.one_le_K hn1 hqn hqpos (fun i => b i (e j))
        (fun i => ((hgood i).2.2.2.1 (e j)).1) (hW (e j) (R.orderEmbOfFin_mem rfl j))
  have hhyb := hybrid q' (fun i j U => U.card = b i (e j)) F (fun i => (hF i).hasShape) Γ hΓne
    (fun _ => 1 / (n : ℝ)) hβ
  have hJx : (auxPrimes x).card ≤ x := by
    unfold auxPrimes primesIoc
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ioc]; omega
  have hrk : r ≤ k := by
    rw [hr]; exact (card_le_univ R).trans (by simp)
  have h8 : 8 * k ≤ n := by
    have h1 := hq.small
    have h2 := hq.one_le_K
    have h3 := hq.le_n
    have h4 : 8 * k ≤ 8 * K * k := by
      calc 8 * k = 8 * 1 * k := by ring
        _ ≤ 8 * K * k := by gcongr
    omega
  have hsum : ∑ _j : Fin r, (1 / (n : ℝ)) = r / n := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  have hnpos : (0 : ℝ) < n := one_pos.trans_le hn1
  have hrn : (r : ℝ) / n ≤ 1 / 4 := by
    rw [div_le_iff₀ hnpos]
    have : (4 * r : ℝ) ≤ n := by exact_mod_cast (show 4 * r ≤ n by omega)
    linarith
  rw [hsum] at hhyb
  have hM : (0 : ℝ) < ∏ j, (q' j : ℝ) :=
    prod_pos fun j _ => by exact_mod_cast (hq.prime (e j)).pos
  have havg : (∏ j, (q' j : ℝ)) / 2 <
      avg (Fintype.piFinset Γ) (fun c => ((sumset q' c F).card : ℝ)) := by
    nlinarith
  obtain ⟨c, hc, hcM⟩ :
      ∃ c ∈ Fintype.piFinset Γ, (∏ j, q' j) < 2 * (sumset q' c F).card := by
    by_contra hcon
    push Not at hcon
    have : avg (Fintype.piFinset Γ) (fun c => ((sumset q' c F).card : ℝ)) ≤
        (∏ j, (q' j : ℝ)) / 2 :=
      avg_le_of_le (Fintype.piFinset_nonempty.2 hΓne) fun c hc => by
        have h := hcon c hc
        have h' : ((2 * (sumset q' c F).card : ℕ) : ℝ) ≤ ((∏ j, q' j : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at h'
        linarith
    linarith
  have hc' : ∀ i, ∃ γ ∈ C, ((t i * γ : ℕ) : ℤ) = c i := fun i =>
    mem_image.1 (Fintype.mem_piFinset.1 hc i)
  choose γ hγ hγc using hc'
  -- the family of sums
  set term : (Fin (s' + 1) → Finset ℕ) → Fin (s' + 1) → ℕ :=
    fun I i => t i * γ i * aS q (S i) (I i) with hterm
  set Sig : Finset ℕ :=
    (Fintype.piFinset fun i => (auxPrimes x).powersetCard (S i).card).image
      (fun I => ∑ i, term I i) with hSig
  have hprod : ∏ j, q' j = ∏ j ∈ R, q j := by
    conv_rhs => rw [← R.image_orderEmbOfFin_univ rfl]
    rw [prod_image (fun a _ b _ h => (R.orderEmbOfFin rfl).injective h)]
  refine ⟨Sig, ?_, ?_⟩
  · intro z hz
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hz
    rw [Fintype.mem_piFinset] at hI
    have hinj : Function.Injective (term I) := by
      intro a a' h
      by_contra hne
      apply hq.not_dvd_term (ht a) (ht a') (fun h' => hne (ht_inj h').symm) (hγ a) (hI a)
      change t a' ∣ term I a
      rw [h]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    refine ⟨univ.image (term I), ?_, ?_, ?_⟩
    · exact card_image_le.trans (by simp)
    · exact sum_image fun a _ a' _ h => hinj h
    · intro u hu
      obtain ⟨i, -, rfl⟩ := mem_image.1 hu
      exact ⟨hq.termOK hT (ht_mem i) (hγ i) (hI i), hq.term_le (ht i) (hγ i) (hI i)⟩
  · have hdvd : ∀ j, q' j ∣ ∏ j ∈ R, q j := fun j => dvd_prod_of_mem q (R.orderEmbOfFin_mem rfl j)
    set φ : ZMod (∏ j ∈ R, q j) → ((j : Fin r) → ZMod (q' j)) :=
      fun m j => ZMod.castHom (hdvd j) (ZMod (q' j)) m with hφ
    have hsub : sumset q' c F ⊆ (Sig.image (fun z : ℕ => (z : ZMod (∏ j ∈ R, q j)))).image φ := by
      intro u hu
      rw [sumset, mem_image] at hu
      obtain ⟨Y, hY, rfl⟩ := hu
      rw [Fintype.mem_piFinset] at hY
      have hX : ∀ i, ∃ I ∈ (auxPrimes x).powersetCard (S i).card,
          Y i = fun j => resid q (aS q (S i) I) (e j) := by
        intro i
        obtain ⟨X, hX, hXY⟩ := mem_image.1 (hY i)
        have := (hgood i).2.2.2.2 (hE'E i hX)
        rw [tupA, mem_image] at this
        obtain ⟨I, hI, hIX⟩ := this
        exact ⟨I, hI, by rw [← hXY, hIX]⟩
      choose I hI hIY using hX
      refine mem_image.2 ⟨((∑ i, term I i : ℕ) : ZMod (∏ j ∈ R, q j)),
        mem_image.2 ⟨_, mem_image.2 ⟨I, Fintype.mem_piFinset.2 hI, rfl⟩, rfl⟩, ?_⟩
      funext j
      simp only [hφ, map_natCast, Finset.sum_apply, hIY, resid, ← hγc, hterm, zsmul_eq_mul]
      push_cast
      rfl
    calc ∏ j ∈ R, q j = ∏ j, q' j := hprod.symm
      _ < 2 * (sumset q' c F).card := hcM
      _ ≤ 2 * ((Sig.image (fun z : ℕ => (z : ZMod (∏ j ∈ R, q j)))).image φ).card := by
          exact Nat.mul_le_mul_left 2 (card_le_card hsub)
      _ ≤ 2 * (Sig.image (fun z : ℕ => (z : ZMod (∏ j ∈ R, q j)))).card := by
          exact Nat.mul_le_mul_left 2 card_image_le


/-- Two sets of residues, each of more than half the size, represent every residue as a sum. -/
theorem exists_add_eq_zmod {M' : ℕ} (hM' : 0 < M') (U V : Finset (ZMod M'))
    (hU : M' < 2 * U.card) (hV : M' < 2 * V.card) (g : ZMod M') :
    ∃ u ∈ U, ∃ v ∈ V, u + v = g := by
  have : NeZero M' := ⟨hM'.ne'⟩
  have hcard : (univ : Finset (ZMod M')).card = M' := by rw [card_univ, ZMod.card]
  have hV' : (V.image (fun v => g - v)).card = V.card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  obtain ⟨u, hu⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ U)
    (subset_univ (V.image (fun v => g - v))) (by omega)
  rw [mem_inter, mem_image] at hu
  obtain ⟨huU, v, hv, rfl⟩ := hu
  exact ⟨g - v, huU, v, hv, sub_add_cancel g v⟩

/-- Summands of two families with disjoint admissible primes are distinct. -/
theorem disjoint_of_termOK {T₁ T₂ : Finset ℕ} (hT : Disjoint T₁ T₂)
    (hT₂ : ∀ t ∈ T₂, DistPrime x q t) {Z₁ Z₂ : Finset ℕ} (h₁ : ∀ u ∈ Z₁, TermOK x q T₁ u)
    (h₂ : ∀ u ∈ Z₂, TermOK x q T₂ u) : Disjoint Z₁ Z₂ := by
  rw [disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨hsq, ⟨t, ht, htu⟩, -⟩ := h₂ u hu₂
  obtain ⟨-, -, hp⟩ := h₁ u hu₁
  obtain ⟨htp, htx, -, htq⟩ := hT₂ t ht
  have hu0 : u ≠ 0 := hsq.ne_zero
  have htu' : t ∈ u.primeFactors := Nat.mem_primeFactors.2 ⟨htp, htu, hu0⟩
  rcases hp t htu' with h | h | ⟨j, hj⟩
  · omega
  · exact disjoint_left.1 hT h ht
  · exact htq j hj

/-- `1 ≤ log n` for `n ≥ 160`. -/
theorem one_le_log (hq : CoverHyp x n K q C) : 1 ≤ Real.log n := by
  have hn : (160 : ℝ) ≤ n := by exact_mod_cast hq.large.trans hq.le_n
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The one-step gain in the form required by `iterate_full`/`iterate_partial`. -/
theorem step (hq : CoverHyp x n K q C) (S : Finset (Fin k)) (hS : S.Nonempty) :
    ∃ d : (Fin k → ℕ) × Finset ((j : Fin k) → ZMod (q j)),
      Good q (auxPrimes x) S d.1 d.2 ∧
      (∀ j, 0 ≤ Real.log (wt K (d.1 j)) ∧ Real.log (wt K (d.1 j)) ≤ Real.log n) ∧
      (S.card : ℝ) / 2 * Real.log ((auxPrimes x).card / (2 * K * S.card)) ≤
        ∑ j ∈ S, Real.log (wt K (d.1 j)) := by
  obtain ⟨b, E, hG, hsum⟩ := hq.exists_good_summand S hS
  refine ⟨(b, E), hG, fun j => ⟨Real.log_nonneg (le_max_left _ _), ?_⟩, hsum⟩
  have hbn : (b j : ℝ) ≤ n := by exact_mod_cast (hG.2.2.2.1 j).2.trans (hq.upper j)
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hq.one_le_K
  have hn : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by have := hq.large; have := hq.le_n; omega)
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  exact max_le hn ((div_le_self (Nat.cast_nonneg _) hK).trans hbn)

end CoverAux

open CoverAux in
/-- **Lemma 3, second assertion**, under `CoverHyp`. For `0 < η ≤ 1/2` there are
`s ≤ 13 L log (2/η)` (`L = log n`) and a set `R` of indices with `|Rᶜ| ≤ η k` such that, for
every set `T` of at least `s` admissible primes (`DistPrime`), some set `Σ` of sums of at most
`s` distinct summands satisfying `TermOK`, each at most `2 x n ∏ q_j`, represents more than half
of the residues modulo `∏_{j ∈ R} q_j`. -/
theorem exists_family_partial (hq : CoverHyp x n K q C) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ s : ℕ, (s : ℝ) ≤ 13 * Real.log n * Real.log (2 / η) ∧
      ∃ R : Finset (Fin k), ((Rᶜ).card : ℝ) ≤ η * k ∧
        ∀ T : Finset ℕ, (∀ t ∈ T, DistPrime x q t) → s ≤ T.card →
          ∃ Sig : Finset ℕ, (∀ z ∈ Sig, ShortSum x q T s (2 * x * n * ∏ j, q j) z) ∧
            (∏ j ∈ R, q j) < 2 * (Sig.image (fun z : ℕ => (z : ZMod (∏ j ∈ R, q j)))).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, ?_, ∅, by simp, fun T _ _ => sig_empty T 0 _⟩
    have h1 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have h2 : 0 ≤ Real.log (2 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
    push_cast
    positivity
  obtain ⟨s, hs, S, d, hgood, R, hR, hW⟩ :=
    iterate_partial hk (Real.log n) ((auxPrimes x).card) K (one_le_log hq)
      (by exact_mod_cast hq.one_le_K) (by exact_mod_cast hq.small)
      (D := (Fin k → ℕ) × Finset ((j : Fin k) → ZMod (q j)))
      (fun S d => Good q (auxPrimes x) S d.1 d.2) (fun d j => Real.log (wt K (d.1 j)))
      (step hq) η hη hη'
  exact ⟨s, hs, R, hR, fun T hT hsT =>
    core hq S (fun i => (d i).1) (fun i => (d i).2) hgood R hW T hT hsT⟩

open CoverAux in
/-- **Lemma 3, first assertion**, under `CoverHyp` with `k ≥ 1` and `K ≥ 2`. There is
`s ≤ 1 + 9 L log (log J / log (J / (2 K k)))`, where `L = log n` and `J = |auxPrimes x|`, such
that, for every set `T` of at least `s` admissible primes (`DistPrime`), some set `Σ` of sums of
at most `s` distinct summands satisfying `TermOK`, each at most `2 x n ∏ q_j`, represents more
than half of the residues modulo `∏ q_j`. -/
theorem exists_family_full (hq : CoverHyp x n K q C) (hk : 1 ≤ k) (hK2 : 2 ≤ K) :
    ∃ s : ℕ, (s : ℝ) ≤ 1 + 9 * Real.log n *
        Real.log (Real.log (auxPrimes x).card / Real.log ((auxPrimes x).card / (2 * K * k))) ∧
      ∀ T : Finset ℕ, (∀ t ∈ T, DistPrime x q t) → s ≤ T.card →
        ∃ Sig : Finset ℕ, (∀ z ∈ Sig, ShortSum x q T s (2 * x * n * ∏ j, q j) z) ∧
          (∏ j, q j) < 2 * (Sig.image (fun z : ℕ => (z : ZMod (∏ j, q j)))).card := by
  obtain ⟨s, -, hs, S, d, hgood, hW⟩ :=
    iterate_full hk (Real.log n) ((auxPrimes x).card) K (one_le_log hq)
      (by exact_mod_cast hK2) (by exact_mod_cast hq.small)
      (D := (Fin k → ℕ) × Finset ((j : Fin k) → ZMod (q j)))
      (fun S d => Good q (auxPrimes x) S d.1 d.2) (fun d j => Real.log (wt K (d.1 j)))
      (step hq)
  exact ⟨s, hs, fun T hT hsT =>
    core hq S (fun i => (d i).1) (fun i => (d i).2) hgood univ (fun j _ => hW j) T hT hsT⟩

open CoverAux in
/-- Eq. (5): two families with disjoint primes `t` represent every residue. -/
theorem exists_sum_modEq {M' s B : ℕ} (hM' : 0 < M') {T₁ T₂ : Finset ℕ} (hT : Disjoint T₁ T₂)
    (hT₂ : ∀ t ∈ T₂, DistPrime x q t) {Sig₁ Sig₂ : Finset ℕ}
    (h₁ : ∀ z ∈ Sig₁, ShortSum x q T₁ s B z) (h₂ : ∀ z ∈ Sig₂, ShortSum x q T₂ s B z)
    (hc₁ : M' < 2 * (Sig₁.image (fun z : ℕ => (z : ZMod M'))).card)
    (hc₂ : M' < 2 * (Sig₂.image (fun z : ℕ => (z : ZMod M'))).card) (y : ℕ) :
    ∃ Z : Finset ℕ, Z.card ≤ 2 * s ∧
      (∀ z ∈ Z, (TermOK x q T₁ z ∨ TermOK x q T₂ z) ∧ z ≤ B ∧ ¬ M' ∣ z) ∧
      (∑ z ∈ Z, z) ≡ y [MOD M'] ∧ ∑ z ∈ Z, z ≤ 2 * s * B := by
  obtain ⟨u, hu, v, hv, huv⟩ := exists_add_eq_zmod hM' _ _ hc₁ hc₂ (y : ZMod M')
  obtain ⟨z₁, hz₁, rfl⟩ := mem_image.1 hu
  obtain ⟨z₂, hz₂, rfl⟩ := mem_image.1 hv
  obtain ⟨Z₁, hZ₁c, hZ₁s, hZ₁⟩ := h₁ z₁ hz₁
  obtain ⟨Z₂, hZ₂c, hZ₂s, hZ₂⟩ := h₂ z₂ hz₂
  have hdisj : Disjoint Z₁ Z₂ :=
    disjoint_of_termOK hT hT₂ (fun u hu => (hZ₁ u hu).1) (fun u hu => (hZ₂ u hu).1)
  have hmem : ∀ z ∈ Z₁ ∪ Z₂, (TermOK x q T₁ z ∨ TermOK x q T₂ z) ∧ z ≤ B := by
    intro z hz
    rcases mem_union.1 hz with h | h
    · exact ⟨Or.inl (hZ₁ z h).1, (hZ₁ z h).2⟩
    · exact ⟨Or.inr (hZ₂ z h).1, (hZ₂ z h).2⟩
  have hsum : ∑ z ∈ Z₁ ∪ Z₂, z = z₁ + z₂ := by rw [sum_union hdisj, hZ₁s, hZ₂s]
  refine ⟨(Z₁ ∪ Z₂).filter (fun z => ¬ M' ∣ z), ?_, ?_, ?_, ?_⟩
  · calc _ ≤ (Z₁ ∪ Z₂).card := card_filter_le _ _
      _ ≤ Z₁.card + Z₂.card := card_union_le _ _
      _ ≤ 2 * s := by omega
  · intro z hz
    obtain ⟨hz, hzM⟩ := mem_filter.1 hz
    exact ⟨(hmem z hz).1, (hmem z hz).2, hzM⟩
  · have hdvd : M' ∣ ∑ z ∈ (Z₁ ∪ Z₂).filter (fun z => M' ∣ z), z :=
      dvd_sum fun z hz => (mem_filter.1 hz).2
    have h1 : ∑ z ∈ (Z₁ ∪ Z₂).filter (fun z => ¬ M' ∣ z), z ≡ z₁ + z₂ [MOD M'] := by
      rw [← hsum, ← sum_filter_not_add_sum_filter (Z₁ ∪ Z₂) (fun z => M' ∣ z)]
      have := (Nat.modEq_zero_iff_dvd.2 hdvd).add_left
        (∑ z ∈ (Z₁ ∪ Z₂).filter (fun z => ¬ M' ∣ z), z)
      rw [add_zero] at this
      exact this.symm
    refine h1.trans ?_
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add]
    exact huv
  · calc _ ≤ ∑ z ∈ Z₁ ∪ Z₂, z := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ (Z₁ ∪ Z₂).card * B := by
          rw [← smul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun z hz => (hmem z hz).2
      _ ≤ (2 * s) * B := by
          gcongr
          exact (card_union_le _ _).trans (by omega)
      _ = 2 * s * B := rfl

end ShortSums
