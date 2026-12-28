/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.CoverDefs
public import Erdos18.Trees

/-!
# Arithmetic and the one-step gain for the covering lemma

Under `CoverHyp`: the Chinese remainder theorem for the summands `aS q S I`, the count of the
residue tuples `tupA q P S`, and the one-step gain `(r/2) log (J / (2 K r))` of eq. (8)
(`CoverHyp.exists_good_summand`). Also the facts about the terms `t c aS q S I` used in `Cover`:
`TermOK`, the size bound, nondivisibility, and the cap (2) for the multipliers `t c`.
-/

@[expose] public section

open Finset

namespace ShortSums

variable {k x n K : ℕ} {q : Fin k → ℕ} {C : Finset ℕ}

namespace CoverStepAux


theorem half_lt (hq : CoverHyp x n K q C) (j : Fin k) : x / 2 < q j := by
  have := hq.lower j; omega

theorem le_of_dvd_C (hq : CoverHyp x n K q C) {c p : ℕ} (hc : c ∈ C) (hp : p.Prime)
    (hd : p ∣ c) : p ≤ x / 4 := by
  have hc' := hq.C_mem c hc
  exact hc'.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)

theorem not_dvd_C (hq : CoverHyp x n K q C) {c p : ℕ} (hc : c ∈ C) (hp : p.Prime)
    (h : x / 4 < p) : ¬ p ∣ c := fun hd => by
  have := le_of_dvd_C hq hc hp hd; omega

theorem coprime_C (hq : CoverHyp x n K q C) {c p : ℕ} (hc : c ∈ C) (hp : p.Prime)
    (h : x / 4 < p) : Nat.Coprime c p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).mpr (not_dvd_C hq hc hp h)).symm

theorem prod_aux_le (hq : CoverHyp x n K q C) {S : Finset (Fin k)} {I : Finset ℕ}
    (hI : I ∈ (auxPrimes x).powersetCard S.card) : ∏ p ∈ I, p ≤ ∏ j ∈ S, q j := by
  rw [mem_powersetCard] at hI
  calc ∏ p ∈ I, p ≤ (x / 2) ^ I.card := prod_aux_le_pow hI.1
    _ ≤ (x / 2 + 1) ^ S.card := by rw [hI.2]; exact Nat.pow_le_pow_left (by omega) _
    _ ≤ ∏ j ∈ S, q j := pow_card_le_prod _ _ _ fun j _ => half_lt hq j

theorem prod_aux_lt (hq : CoverHyp x n K q C) {S : Finset (Fin k)} {I : Finset ℕ}
    (hI : I ∈ (auxPrimes x).powersetCard S.card) (hS : S.Nonempty) :
    ∏ p ∈ I, p < ∏ j ∈ S, q j := by
  rw [mem_powersetCard] at hI
  calc ∏ p ∈ I, p ≤ (x / 2) ^ I.card := prod_aux_le_pow hI.1
    _ < (x / 2 + 1) ^ S.card := by
        rw [hI.2]; exact Nat.pow_lt_pow_left (by omega) hS.card_pos.ne'
    _ ≤ ∏ j ∈ S, q j := pow_card_le_prod _ _ _ fun j _ => half_lt hq j

theorem prod_compl_pos (hq : CoverHyp x n K q C) (S : Finset (Fin k)) :
    0 < ∏ j ∈ Sᶜ, q j :=
  prod_pos fun j _ => (hq.prime j).pos

theorem aS_le (hq : CoverHyp x n K q C) {S : Finset (Fin k)} {I : Finset ℕ}
    (hI : I ∈ (auxPrimes x).powersetCard S.card) : aS q S I ≤ ∏ j, q j := by
  rw [← prod_mul_prod_compl S, aS, mul_comm (∏ j ∈ S, q j)]
  exact Nat.mul_le_mul_left _ (prod_aux_le hq hI)

theorem aS_lt (hq : CoverHyp x n K q C) {S : Finset (Fin k)} {I : Finset ℕ}
    (hI : I ∈ (auxPrimes x).powersetCard S.card) (hS : S.Nonempty) :
    aS q S I < ∏ j, q j := by
  rw [← prod_mul_prod_compl S, aS, mul_comm (∏ j ∈ S, q j)]
  exact Nat.mul_lt_mul_of_pos_left (prod_aux_lt hq hI hS) (prod_compl_pos hq S)

/-- `J ^ r ≤ r ^ r * C(J, r)` when `r ≤ J`. -/
theorem pow_le_pow_mul_choose {J r : ℕ} (h : r ≤ J) : J ^ r ≤ r ^ r * J.choose r := by
  have h1 : r.factorial * J ^ r ≤ r.factorial * (r ^ r * J.choose r) := by
    calc r.factorial * J ^ r = (∏ i ∈ range r, (r - i)) * ∏ _i ∈ range r, J := by
          rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, prod_const,
            card_range]
      _ = ∏ i ∈ range r, ((r - i) * J) := prod_mul_distrib.symm
      _ ≤ ∏ i ∈ range r, (r * (J - i)) := by
          refine prod_le_prod fun i hi => ?_
          have hi := mem_range.1 hi
          have h1 : i ≤ r := hi.le
          have h2 : i ≤ J := by omega
          zify [h1, h2]
          have h3 : (r : ℤ) ≤ J := by exact_mod_cast h
          have h4 : (0 : ℤ) ≤ i := by positivity
          nlinarith
      _ = r ^ r * J.descFactorial r := by
          rw [prod_mul_distrib, prod_const, card_range, Nat.descFactorial_eq_prod_range]
      _ = r.factorial * (r ^ r * J.choose r) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos r)

end CoverStepAux

open CoverStepAux

namespace CoverHyp

/-- Chinese remainder theorem for a subset of the moduli. -/
theorem modEq_prod_sub (hq : CoverHyp x n K q C) (R : Finset (Fin k)) {a b : ℕ}
    (h : ∀ j ∈ R, (a : ZMod (q j)) = b) : a ≡ b [MOD ∏ j ∈ R, q j] := by
  rw [Nat.modEq_iff_dvd]
  have hd : ∀ j ∈ R, ((q j : ℕ) : ℤ) ∣ (b : ℤ) - a := fun j hj =>
    Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp (h j hj))
  have hc : (R : Set (Fin k)).Pairwise fun i j =>
      IsCoprime ((q i : ℕ) : ℤ) ((q j : ℕ) : ℤ) := by
    intro i _ j _ hij
    exact Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes (hq.prime i) (hq.prime j)).mpr (hq.inj.ne hij))
  exact_mod_cast Finset.prod_dvd_of_coprime hc hd

/-- There are `C(J, |S|)` tuples in `tupA q (auxPrimes x) S`, where `J = |auxPrimes x|`: distinct
sets of auxiliary primes give distinct residue tuples. -/
theorem card_tupA (hq : CoverHyp x n K q C) (S : Finset (Fin k)) :
    (tupA q (auxPrimes x) S).card = (auxPrimes x).card.choose S.card := by
  rw [tupA, card_image_of_injOn, card_powersetCard]
  intro I hI I' hI' h
  simp only at h
  rw [mem_coe] at hI hI'
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [card_empty, mem_powersetCard, card_eq_zero] at hI hI'
    rw [hI.2, hI'.2]
  have hmod : aS q S I ≡ aS q S I' [MOD ∏ j ∈ univ, q j] :=
    hq.modEq_prod_sub univ fun j _ => congrFun h j
  have h1 := hmod.eq_of_lt_of_lt (aS_lt hq hI hS) (aS_lt hq hI' hS)
  rw [aS, aS] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left (prod_compl_pos hq S) h1
  have hp : ∀ J ∈ (auxPrimes x).powersetCard S.card, ∀ p ∈ J, p.Prime := fun J hJ p hp =>
    (mem_aux ((mem_powersetCard.mp hJ).1 hp)).2.2
  rw [← Nat.primeFactors_prod (hp I hI), ← Nat.primeFactors_prod (hp I' hI'), h2]

/-- The one-step gain, eq. (8). -/
theorem exists_good_summand (hq : CoverHyp x n K q C) (S : Finset (Fin k))
    (hS : S.Nonempty) :
    ∃ b E, Good q (auxPrimes x) S b E ∧
      (S.card : ℝ) / 2 * Real.log ((auxPrimes x).card / (2 * K * S.card)) ≤
        ∑ j ∈ S, Real.log (wt K (b j)) := by
  set A := tupA q (auxPrimes x) S with hA
  set J := (auxPrimes x).card with hJdef
  set r := S.card with hrdef
  have hK := hq.one_le_K
  have hrk : r ≤ k := (card_le_univ S).trans (Fintype.card_fin k).le
  have hr0 : 0 < r := hS.card_pos
  have hJ : 8 * K * r ≤ J := (Nat.mul_le_mul_left _ hrk).trans hq.small
  have hrJ : r ≤ J := by nlinarith
  have hcard : A.card = J.choose r := hq.card_tupA S
  have hAne : A.Nonempty := by
    rw [← card_pos, hcard]
    exact Nat.choose_pos hrJ
  obtain ⟨E, hEA, b, hb, hb1, hcardA⟩ := prune K hK A hAne
  have himg_off : ∀ j ∉ S, (A.image fun e => e j).card ≤ 1 := by
    intro j hj
    refine card_le_one.2 fun a ha a' ha' => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 ha
    obtain ⟨e', he', rfl⟩ := mem_image.1 ha'
    rw [tupA_apply_of_notMem S he hj, tupA_apply_of_notMem S he' hj]
  have hb_off : ∀ j ∉ S, b j = 1 := fun j hj =>
    le_antisymm ((hb1 j).2.trans (himg_off j hj)) (hb1 j).1
  have himg_q : ∀ j, (A.image fun e => e j).card ≤ q j := by
    intro j
    have : NeZero (q j) := ⟨(hq.prime j).ne_zero⟩
    exact (card_le_univ _).trans (ZMod.card (q j)).le
  refine ⟨b, E, ⟨hS, hb, hb_off, fun j => ⟨(hb1 j).1, (hb1 j).2.trans (himg_q j)⟩, hEA⟩,
    ?_⟩
  -- the weight bound
  have hwt1 : ∀ m, 1 ≤ wt K m := fun m => le_max_left _ _
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK'
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hprod1 : ∏ j, (if (A.image fun e => e j).card ≤ 1 then (1 : ℝ) else 2 * K) ≤
      (2 * K) ^ r := by
    calc _ ≤ ∏ j, (if j ∈ S then (2 * K : ℝ) else 1) := by
          refine prod_le_prod₀ (fun j _ => by split_ifs <;> linarith) fun j _ => ?_
          by_cases hj : j ∈ S
          · rw [ite_eq_left hj]; split_ifs <;> linarith
          · rw [ite_eq_right hj, ite_eq_left (himg_off j hj)]
      _ = (2 * K) ^ r := by rw [prod_ite_mem, univ_inter, prod_const]
  have hwt_one : wt K 1 = 1 :=
    max_eq_left (by rw [Nat.cast_one]; exact div_le_one_of_le₀ hK' hK0.le)
  have hprod2 : ∏ j, wt K (b j) ^ 2 = ∏ j ∈ S, wt K (b j) ^ 2 := by
    refine (prod_subset (subset_univ S) fun j _ hj => ?_).symm
    rw [hb_off j hj, hwt_one, one_pow]
  have hchoose : (J : ℝ) ^ r ≤ (r : ℝ) ^ r * (J.choose r : ℝ) := by
    exact_mod_cast pow_le_pow_mul_choose hrJ
  have hP : ((J : ℝ) / (2 * K * r)) ^ r ≤ ∏ j ∈ S, wt K (b j) ^ 2 := by
    have hpos : (0 : ℝ) < (2 * K * r) ^ r := pow_pos (by positivity) _
    have hnn : (0 : ℝ) ≤ ∏ j ∈ S, wt K (b j) ^ 2 := by positivity
    rw [div_pow, div_le_iff₀ hpos]
    calc (J : ℝ) ^ r ≤ (r : ℝ) ^ r * (J.choose r : ℝ) := hchoose
      _ = (r : ℝ) ^ r * (A.card : ℝ) := by rw [hcard]
      _ ≤ (r : ℝ) ^ r * ((2 * K) ^ r * ∏ j ∈ S, wt K (b j) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (hcardA.trans ?_) (by positivity)
          rw [hprod2]; exact mul_le_mul_of_nonneg_right hprod1 hnn
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have hJpos : (0 : ℝ) < J / (2 * K * r) := by
    have : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
    positivity
  rw [prod_pow] at hP
  have hlog := Real.log_le_log (pow_pos hJpos r) hP
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [← Real.log_prod fun j _ => (zero_lt_one.trans_le (hwt1 _)).ne']
  push_cast at hlog
  linarith

/-- Under `CoverHyp`, suppose every `t ∈ T` satisfies `DistPrime x q t`. For `t ∈ T`, `c ∈ C`
and a set `I` of `|S|` auxiliary primes, `t * c * aS q S I` satisfies `TermOK x q T`. -/
theorem termOK (hq : CoverHyp x n K q C) {T : Finset ℕ} (hT : ∀ t ∈ T, DistPrime x q t)
    {t c : ℕ} (ht : t ∈ T) (hc : c ∈ C) {S : Finset (Fin k)} {I : Finset ℕ}
    (hI : I ∈ (auxPrimes x).powersetCard S.card) :
    TermOK x q T (t * c * aS q S I) := by
  have ht' := hT t ht
  have htx : x / 2 < t := by have := ht'.2.1; omega
  have hIsub := (mem_powersetCard.mp hI).1
  have hc' := hq.C_mem c hc
  refine ⟨?_, ⟨t, ht, dvd_mul_of_dvd_left (dvd_mul_right t c) _⟩, ?_⟩
  · rw [aS, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
    refine ⟨?_, ⟨?_, ht'.1.squarefree, hc'.2.1⟩, ⟨?_, ?_, ?_⟩⟩
    · refine Nat.Coprime.mul_left (Nat.Coprime.mul_right ?_ ?_) (Nat.Coprime.mul_right ?_ ?_)
      · exact Nat.Coprime.prod_right fun j _ =>
          (Nat.coprime_primes ht'.1 (hq.prime j)).mpr (ht'.2.2.2 j)
      · refine Nat.Coprime.prod_right fun p hp => ?_
        have hp' := mem_aux (hIsub hp)
        exact (Nat.coprime_primes ht'.1 hp'.2.2).mpr (by omega)
      · exact Nat.Coprime.prod_right fun j _ =>
          coprime_C hq hc (hq.prime j) (by have := half_lt hq j; omega)
      · refine Nat.Coprime.prod_right fun p hp => ?_
        have hp' := mem_aux (hIsub hp)
        exact coprime_C hq hc hp'.2.2 hp'.1
    · exact (Nat.Prime.coprime_iff_not_dvd ht'.1).mpr (not_dvd_C hq hc ht'.1 (by omega))
    · refine Nat.Coprime.prod_left fun j _ => Nat.Coprime.prod_right fun p hp => ?_
      have hp' := mem_aux (hIsub hp)
      have := half_lt hq j
      exact (Nat.coprime_primes (hq.prime j) hp'.2.2).mpr (by omega)
    · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij => ?_)
        fun j _ => (hq.prime j).squarefree
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hq.prime i) (hq.prime j)).mpr (hq.inj.ne hij))
    · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp p' hp' hpp => ?_)
        fun p hp => (mem_aux (hIsub hp)).2.2.squarefree
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (mem_aux (hIsub hp)).2.2 (mem_aux (hIsub hp')).2.2).mpr hpp)
  · intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    rcases (Nat.Prime.dvd_mul hp'.1).mp hp'.2.1 with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp'.1).mp h1 with h2 | h2
      · right; left; rwa [(Nat.prime_dvd_prime_iff_eq hp'.1 ht'.1).mp h2]
      · left; have := le_of_dvd_C hq hc hp'.1 h2; omega
    · rw [aS] at h1
      rcases (Nat.Prime.dvd_mul hp'.1).mp h1 with h2 | h2
      · right; right
        obtain ⟨j, -, hj⟩ := (hp'.1.prime.dvd_finsetProd_iff _).mp h2
        exact ⟨j, (Nat.prime_dvd_prime_iff_eq hp'.1 (hq.prime j)).mp hj⟩
      · left
        obtain ⟨p', hp'I, hd⟩ := (hp'.1.prime.dvd_finsetProd_iff _).mp h2
        have := mem_aux (hIsub hp'I)
        rw [(Nat.prime_dvd_prime_iff_eq hp'.1 this.2.2).mp hd]
        exact this.2.1

/-- The summand `t c aS q S I` is at most `2 x n ∏ q_j`. -/
theorem term_le (hq : CoverHyp x n K q C) {t c : ℕ} (ht : DistPrime x q t) (hc : c ∈ C)
    {S : Finset (Fin k)} {I : Finset ℕ} (hI : I ∈ (auxPrimes x).powersetCard S.card) :
    t * c * aS q S I ≤ 2 * x * n * ∏ j, q j :=
  Nat.mul_le_mul (Nat.mul_le_mul ht.2.2.1 (hq.C_mem c hc).2.2.1) (aS_le hq hI)

/-- An admissible prime `t' ≠ t` does not divide the summand `t c aS q S I`. -/
theorem not_dvd_term (hq : CoverHyp x n K q C) {t t' c : ℕ} (ht : DistPrime x q t)
    (ht' : DistPrime x q t') (hne : t' ≠ t) (hc : c ∈ C) {S : Finset (Fin k)} {I : Finset ℕ}
    (hI : I ∈ (auxPrimes x).powersetCard S.card) : ¬ t' ∣ t * c * aS q S I := by
  intro hd
  have h1 := ht'.1
  have htx : x / 2 < t' := by have := ht'.2.1; omega
  rcases (Nat.Prime.dvd_mul h1).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul h1).mp h with h | h
    · exact hne ((Nat.prime_dvd_prime_iff_eq h1 ht.1).mp h)
    · exact not_dvd_C hq hc h1 (by omega) h
  · rw [aS] at h
    rcases (Nat.Prime.dvd_mul h1).mp h with h | h
    · obtain ⟨j, -, hj⟩ := (h1.prime.dvd_finsetProd_iff _).mp h
      exact ht'.2.2.2 j ((Nat.prime_dvd_prime_iff_eq h1 (hq.prime j)).mp hj)
    · obtain ⟨p, hp, hdp⟩ := (h1.prime.dvd_finsetProd_iff _).mp h
      have hp' := mem_aux ((mem_powersetCard.mp hI).1 hp)
      have := Nat.le_of_dvd hp'.2.2.pos hdp
      omega

/-- For an admissible prime `t` and `c ∈ C`, `t c` is nonzero modulo each `q j`. -/
theorem cast_ne_zero (hq : CoverHyp x n K q C) {t c : ℕ} (ht : DistPrime x q t)
    (hc : c ∈ C) (j : Fin k) : ((t * c : ℕ) : ZMod (q j)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have hj := half_lt hq j
  rcases (Nat.Prime.dvd_mul (hq.prime j)).mp hd with h | h
  · exact ht.2.2.2 j ((Nat.prime_dvd_prime_iff_eq (hq.prime j) ht.1).mp h).symm
  · exact not_dvd_C hq hc (hq.prime j) (by omega) h

/-- The cap (2) for the multipliers `t c`. -/
theorem cap (hq : CoverHyp x n K q C) {t : ℕ} (ht : DistPrime x q t) (j : Fin k)
    (v : ZMod (q j)) :
    q j * (C.filter (fun c : ℕ => ((t * c : ℕ) : ZMod (q j)) = v)).card ≤ K * C.card := by
  have := Fact.mk (hq.prime j)
  have ht0 : (t : ZMod (q j)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact ht.2.2.2 j ((Nat.prime_dvd_prime_iff_eq (hq.prime j) ht.1).mp h).symm
  have hf : C.filter (fun c : ℕ => ((t * c : ℕ) : ZMod (q j)) = v) =
      C.filter (fun c : ℕ => (c : ZMod (q j)) = (t : ZMod (q j))⁻¹ * v) := by
    refine filter_congr fun c _ => ?_
    rw [Nat.cast_mul, eq_inv_mul_iff_mul_eq₀ ht0]
  rw [hf]
  exact hq.C_cap j _

end CoverHyp

end ShortSums
