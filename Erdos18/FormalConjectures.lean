/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalConjectures.ErdosProblems.«18»
public import Erdos18.UpperBound
public import Erdos18.LowerBound

/-!
# The Formal Conjectures statements

This file imports `FormalConjectures/ErdosProblems/18.lean` from Formal Conjectures and proves
* its three statements, as `ShortSums.erdos_18a : type_of% Erdos18.erdos_18a` and so on;
* `ShortSums.erdos_18_kominers`, the statement `h(n!) ≍ (log n)²` using the
  Formal Conjectures definition `Erdos18.practicalH`.
* `ShortSums.practicalH_of_primorial_dvd_all`, the upper bound of Theorem 1 for every `n ≥ 2`
  and `n# ∣ N ∣ n!`, which also records that `N` is practical.

The upper bound is `sumDiv_of_primorial_dvd` and the lower bound is `sumDiv_factorial_lower`.
Since `n!` is practical, `practicalH n!` is the least `h` such that every `1 ≤ m ≤ n!` is a sum
of at most `h` distinct divisors of `n!` (`practicalH_le_of_sumDiv`, `sumDiv_practicalH`).
-/

@[expose] public section

open Filter Real

namespace ShortSums

/-- If every `1 ≤ m ≤ n` is a sum of at most `K` distinct divisors of `n`, then
`practicalH n ≤ K`. -/
theorem practicalH_le_of_sumDiv {n K : ℕ} (h : ∀ m, 1 ≤ m → m ≤ n → SumDiv n m K) :
    Erdos18.practicalH n ≤ K := by
  refine Finset.sup_le fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  obtain ⟨B, hB, hsum, hcard⟩ := h m hm.1 hm.2
  have hmem : B.card ∈ {k | ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card = k ∧
      m ∈ subsetSums (D : Set ℕ)} :=
    ⟨B, hB, rfl, B, subset_rfl, hsum.symm⟩
  exact (Nat.sInf_le hmem).trans hcard

/-- For practical `N`, every `1 ≤ m ≤ N` is a sum of at most `practicalH N` distinct divisors. -/
theorem sumDiv_practicalH {N : ℕ} (hN : Nat.IsPractical N) {m : ℕ} (hm1 : 1 ≤ m)
    (hmN : m ≤ N) : SumDiv N m (Erdos18.practicalH N) := by
  set S := {k | ∃ D : Finset ℕ, D ⊆ N.divisors ∧ D.card = k ∧ m ∈ subsetSums (D : Set ℕ)}
    with hSdef
  have hne : S.Nonempty := by
    obtain ⟨B, hB, hsum⟩ := hN m hmN
    exact ⟨B.card, B, by exact_mod_cast hB, rfl, B, subset_rfl, hsum⟩
  obtain ⟨D, hD, hDcard, B, hBD, hBsum⟩ := Nat.sInf_mem hne
  have hle : sInf S ≤ Erdos18.practicalH N :=
    Finset.le_sup (f := fun m => sInf {k | ∃ D : Finset ℕ, D ⊆ N.divisors ∧ D.card = k ∧
      m ∈ subsetSums (D : Set ℕ)}) (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)
  refine ⟨B, (Finset.coe_subset.mp hBD).trans hD, hBsum.symm, ?_⟩
  calc B.card ≤ D.card := Finset.card_le_card (Finset.coe_subset.mp hBD)
    _ = sInf S := hDcard
    _ ≤ _ := hle

/-- `n# ∣ n!`. -/
theorem primorial_dvd_factorial (n : ℕ) : primorial n ∣ n.factorial := by
  unfold primorial
  refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
  · exact (Finset.mem_filter.mp hp).2.prime
  · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact Nat.dvd_factorial hp2.pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1))

/-- **Theorem 1 of [Ko26].** `h(n!) ≍ (log n)²`. -/
theorem erdos_18_kominers :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * log n ^ 2 ≤ (Erdos18.practicalH n.factorial : ℝ) ∧
        (Erdos18.practicalH n.factorial : ℝ) ≤ C * log n ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := sumDiv_factorial_lower
  obtain ⟨C, n₀, hC⟩ := sumDiv_of_primorial_dvd
  refine ⟨c, max C 0, hc, ?_⟩
  filter_upwards [hlow, eventually_ge_atTop n₀] with n hn hn₀
  refine ⟨hn _ fun m hm1 hmN =>
    sumDiv_practicalH (Erdos18.factorial_isPractical n) hm1 hmN, ?_⟩
  have hle : Erdos18.practicalH n.factorial ≤ ⌊max C 0 * log n ^ 2⌋₊ :=
    practicalH_le_of_sumDiv fun m _ hm =>
      (hC n hn₀ n.factorial (primorial_dvd_factorial n) dvd_rfl m hm).mono
        (Nat.floor_le_floor (by gcongr; exact le_max_left _ _))
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))

/-- Erdős Problem 18, Conjecture 3: `h(n!) < (log n)³` for large `n`. -/
theorem erdos_18c : type_of% Erdos18.erdos_18c := by
  obtain ⟨c, C, -, h⟩ := erdos_18_kominers
  refine ⟨3, by norm_num, ?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, hlog.eventually_gt_atTop (max C 1)] with n hn hL
  have hL1 : 1 < log n := (le_max_right _ _).trans_lt hL
  have hLC : C < log n := (le_max_left _ _).trans_lt hL
  calc (Erdos18.practicalH n.factorial : ℝ) ≤ C * log n ^ 2 := hn.2
    _ < log n * log n ^ 2 := by gcongr
    _ = log n ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring

/-- Erdős Problem 18, Conjecture 2. -/
theorem erdos_18b : type_of% Erdos18.erdos_18b :=
  Erdos18.erdos_18b_of_erdos_18c ShortSums.erdos_18c

/-- Erdős Problem 18, Conjecture 1. -/
theorem erdos_18a : type_of% Erdos18.erdos_18a :=
  Erdos18.erdos_18a_of_erdos_18c ShortSums.erdos_18c

/-- The general upper bound over the entire range in Theorem 1, with
practicality explicit so that every minimum defining practicalH is attained. -/
theorem practicalH_of_primorial_dvd_all :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ N : ℕ, primorial n ∣ N → N ∣ n.factorial →
      Nat.IsPractical N ∧ (Erdos18.practicalH N : ℝ) ≤ C * Real.log n ^ 2 := by
  obtain ⟨C, n₀, hC⟩ := sumDiv_of_primorial_dvd
  let B := Nat.log 2 n₀.factorial + 1
  let C' := max C ((B : ℝ) / Real.log 2 ^ 2)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBpos : 0 < B := Nat.succ_pos _
  have hC' : 0 < C' := lt_of_lt_of_le (by positivity : 0 < (B : ℝ) / Real.log 2 ^ 2)
    (le_max_right _ _)
  refine ⟨C', hC', ?_⟩
  intro n hn N hP hN
  have hrep : ∀ R ≤ N, SumDiv N R ⌊C' * Real.log n ^ 2⌋₊ := by
    intro R hR
    by_cases hlarge : n₀ ≤ n
    · exact (hC n hlarge N hP hN R hR).mono (Nat.floor_le_floor
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    have hNpos := Nat.pos_of_dvd_of_pos hN (Nat.factorial_pos n)
    have hdense : TwoDense N := by
      refine twoDense_of_initialSegment hNpos ?_
      intro p q hp hq hpN hqp
      have hpn : p ≤ n := hp.dvd_factorial.mp (hpN.trans hN)
      exact (hq.dvd_primorial_iff.mpr (hqp.le.trans hpn)).trans hP
    obtain ⟨S, hS, hs, hc, -⟩ := greedy hdense hR
    have hle : R ≤ n₀.factorial := hR.trans (Nat.le_of_dvd (Nat.factorial_pos _)
      (hN.trans (Nat.factorial_dvd_factorial (le_of_not_ge hlarge))))
    have hcard : S.card ≤ B := hc.trans (Nat.add_le_add_right (Nat.log_mono_right hle) 1)
    have hlog : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    refine ⟨S, hS, hs, hcard.trans (Nat.le_floor ?_)⟩
    calc (B : ℝ) ≤ C' * Real.log 2 ^ 2 :=
           (div_le_iff₀ (by positivity : 0 < Real.log 2 ^ 2)).mp (le_max_right _ _)
      _ ≤ C' * Real.log n ^ 2 := by gcongr
  constructor
  · intro m hm
    obtain ⟨S, hS, hs, -⟩ := hrep m hm
    exact ⟨S, by exact_mod_cast hS, hs.symm⟩
  · have hle : Erdos18.practicalH N ≤ ⌊C' * Real.log n ^ 2⌋₊ :=
      practicalH_le_of_sumDiv fun m _ hm => hrep m hm
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))

end ShortSums
