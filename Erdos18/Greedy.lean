/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Defs

/-!
# The greedy algorithm (Lemma 6 of the paper)

If consecutive divisors of `A` have ratio at most `2`, then the greedy algorithm writes every
`1 ≤ u ≤ A` as a sum of at most `1 + ⌊log₂ u⌋` distinct divisors of `A`. By Bertrand's postulate
this applies to every `A` whose prime support is an initial segment of the primes, e.g. to
primorials.
-/

@[expose] public section

open Finset

namespace ShortSums

/-- Every `1 ≤ u ≤ A` has a divisor `d` of `A` with `d ≤ u < 2 d`. -/
def TwoDense (A : ℕ) : Prop := ∀ u, 1 ≤ u → u ≤ A → ∃ d, d ∣ A ∧ d ≤ u ∧ u < 2 * d

/-- `1` is 2-dense. -/
theorem twoDense_one : TwoDense 1 := by
  intro u hu1 hu
  exact ⟨1, dvd_rfl, by omega, by omega⟩

/-- If `A` is 2-dense and `p ≤ 2A`, then `A p` is 2-dense. -/
theorem TwoDense.mul_of_le {A p : ℕ} (hA : TwoDense A) (hp : p ≤ 2 * A) :
    TwoDense (A * p) := by
  intro u hu1 hu
  rcases le_or_gt u A with huA | huA
  · obtain ⟨d, hdA, hdu, hud⟩ := hA u hu1 huA
    exact ⟨d, hdA.mul_right p, hdu, hud⟩
  rcases lt_or_ge u p with hup | hup
  · exact ⟨A, dvd_mul_right A p, huA.le, by omega⟩
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at hu; omega
    · exact h
  have hv1 : 1 ≤ u / p := Nat.div_pos hup hp0
  have hvA : u / p ≤ A := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hu)
  obtain ⟨d, hdA, hdv, hvd⟩ := hA (u / p) hv1 hvA
  refine ⟨d * p, Nat.mul_dvd_mul_right hdA p, ?_, ?_⟩
  · calc d * p ≤ u / p * p := Nat.mul_le_mul_right p hdv
      _ ≤ u := Nat.div_mul_le_self u p
  · calc u < p * (u / p + 1) := Nat.lt_mul_div_succ u hp0
      _ ≤ p * (2 * d) := Nat.mul_le_mul_left p (by omega)
      _ = 2 * (d * p) := by ring

/-- If every prime below a prime factor of `A` also divides `A`, then `A` is `TwoDense`. -/
theorem twoDense_of_initialSegment {A : ℕ} (hA0 : 0 < A)
    (hA : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ A → q < p → q ∣ A) : TwoDense A := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
  rcases Nat.lt_or_ge A 2 with h1 | h1
  · obtain rfl : A = 1 := by omega
    exact twoDense_one
  -- `p` is the largest prime factor of `A`
  have hne : A.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd (show A ≠ 1 by omega)
    exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpA, hA0.ne'⟩⟩
  obtain ⟨p, hp, hpA, hmax⟩ : ∃ p, p.Prime ∧ p ∣ A ∧ ∀ r, r.Prime → r ∣ A → r ≤ p := by
    obtain ⟨hp, hpA, -⟩ := Nat.mem_primeFactors.1 (A.primeFactors.max'_mem hne)
    exact ⟨_, hp, hpA, fun r hr hrA =>
      A.primeFactors.le_max' r (Nat.mem_primeFactors.2 ⟨hr, hrA, hA0.ne'⟩)⟩
  obtain ⟨A', hA'⟩ := hpA
  have hp2 := hp.two_le
  have hA'0 : 0 < A' := by
    rcases Nat.eq_zero_or_pos A' with h | h
    · subst h; omega
    · exact h
  have hA'lt : A' < A := by rw [hA']; nlinarith
  -- primes other than `p` dividing `A` divide `A'`
  have hdiv : ∀ q, q.Prime → q ∣ A → q ≠ p → q ∣ A' := by
    intro q hq hqA hqp
    rw [hA'] at hqA
    exact ((Nat.coprime_primes hq hp).2 hqp).dvd_of_dvd_mul_left hqA
  have hA'seg : ∀ r q : ℕ, r.Prime → q.Prime → r ∣ A' → q < r → q ∣ A' := by
    intro r q hr hq hrA' hqr
    have hrA : r ∣ A := hA' ▸ hrA'.mul_left p
    refine hdiv q hq (hA r q hr hq hrA hqr) ?_
    rintro rfl
    have := hmax r hr hrA
    omega
  have hpA' : p ≤ 2 * A' := by
    rcases eq_or_ne p 2 with h2 | h2
    · omega
    have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
    obtain ⟨r, hr, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 2) (by omega)
    have hrp : r < p := by omega
    have hrA' : r ∣ A' := hdiv r hr (hA p r hp hr ⟨A', hA'⟩ hrp) (by omega)
    have := Nat.le_of_dvd hA'0 hrA'
    omega
  have := (ih A' hA'lt hA'0 hA'seg).mul_of_le hpA'
  rwa [hA', mul_comm]

/-- Every primorial `x#` is 2-dense. -/
theorem twoDense_primorial (x : ℕ) : TwoDense (primorial x) := by
  refine twoDense_of_initialSegment (primorial_pos x) ?_
  intro p q hp hq hpd hqp
  rw [hp.dvd_primorial_iff] at hpd
  rw [hq.dvd_primorial_iff]
  omega

/-- The greedy algorithm. -/
theorem greedy {A : ℕ} (hA : TwoDense A) {u : ℕ} (hu : u ≤ A) :
    ∃ B : Finset ℕ, B ⊆ A.divisors ∧ ∑ b ∈ B, b = u ∧ B.card ≤ Nat.log 2 u + 1 ∧
      ∀ b ∈ B, b ≤ u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · exact ⟨∅, by simp, by simp, by simp, by simp⟩
  obtain ⟨d, hdA, hdu, hud⟩ := hA u hu0 hu
  have hA0 : A ≠ 0 := by omega
  have hdmem : d ∈ A.divisors := Nat.mem_divisors.2 ⟨hdA, hA0⟩
  rcases eq_or_ne d u with rfl | hdu'
  · exact ⟨{d}, Finset.singleton_subset_iff.2 hdmem, by simp, by simp, by simp⟩
  obtain ⟨B', hB'sub, hB'sum, hB'card, hB'le⟩ := ih (u - d) (by omega) (by omega)
  have hdn : d ∉ B' := fun h => by have := hB'le d h; omega
  refine ⟨insert d B', Finset.insert_subset_iff.2 ⟨hdmem, hB'sub⟩, ?_, ?_, ?_⟩
  · rw [Finset.sum_insert hdn, hB'sum]; omega
  · rw [Finset.card_insert_of_notMem hdn]
    have hlog : Nat.log 2 (u - d) + 1 ≤ Nat.log 2 u := by
      rw [← Nat.log_mul_base (by norm_num) (by omega)]
      exact Nat.log_mono_right (by omega)
    omega
  · intro b hb
    rw [Finset.mem_insert] at hb
    rcases hb with rfl | hb
    · exact hdu
    · have := hB'le b hb; omega

/-- The greedy algorithm on `x#`, in `SumDiv` form. -/
theorem sumDiv_greedy {x u : ℕ} (hu : u ≤ primorial x) :
    SumDiv (primorial x) u (Nat.log 2 u + 1) := by
  obtain ⟨B, hB, hs, hc, -⟩ := greedy (twoDense_primorial x) hu
  exact ⟨B, hB, hs, hc⟩

end ShortSums
