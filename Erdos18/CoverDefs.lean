/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.PrimeEstimates

/-!
# Setting for the covering lemma

Fix primes `q 0, …, q (k-1)` in `(x/2, n]` (the modulus `M = ∏ q j`), the auxiliary primes
`P = (x/4, x/2]`, and a set `C` of squarefree multipliers `≤ n` with prime factors `≤ x/4`
satisfying the cap `Pr(c ≡ v mod q_j) ≤ K / q_j` (eq. (2) of the paper).
* `resid q n`: the residues of `n` modulo the `q j`.
* `aS q S I = (∏_{j ∉ S} q j) ∏_{p ∈ I} p`: the summands of the paper's family (1).
* `tupA q P S`: the residue tuples of `{aS q S I : I ⊆ P, |I| = |S|}`.
* `Good q P S b E`: `E ⊆ tupA q P S` realizes `b`, with `b j = 1` off `S`.
* `multSet x`: the squarefree integers in `[1, x/4]`, the multipliers used by `Local` and `Many`.
-/

@[expose] public section
open Finset

namespace ShortSums

variable {k : ℕ}

/-- Residues of `n` modulo each `q j`. -/
def resid (q : Fin k → ℕ) (n : ℕ) : (j : Fin k) → ZMod (q j) := fun j => (n : ZMod (q j))

/-- `aS q S I = (∏_{j ∉ S} q j) * ∏_{p ∈ I} p`. -/
def aS (q : Fin k → ℕ) (S : Finset (Fin k)) (I : Finset ℕ) : ℕ := (∏ j ∈ Sᶜ, q j) * ∏ p ∈ I, p

/-- The residue tuples of the family `A_S`. -/
def tupA (q : Fin k → ℕ) (P : Finset ℕ) (S : Finset (Fin k)) :
    Finset ((j : Fin k) → ZMod (q j)) :=
  (P.powersetCard S.card).image (fun I => resid q (aS q S I))

/-- The squarefree integers in `[1, x/4]`. -/
def multSet (x : ℕ) : Finset ℕ := (Icc 1 (x / 4)).filter Squarefree

/-- The auxiliary primes `P = (x/4, x/2]`. -/
def auxPrimes (x : ℕ) : Finset ℕ := primesIoc (x / 4) (x / 2)

/-- A good summand: a nonempty set `S` of active coordinates and a subset `E` of `tupA q P S`
realizing `b`, with `b j = 1` at inactive coordinates and `1 ≤ b j ≤ q j`. -/
def Good (q : Fin k → ℕ) (P : Finset ℕ) (S : Finset (Fin k)) (b : Fin k → ℕ)
    (E : Finset ((j : Fin k) → ZMod (q j))) : Prop :=
  S.Nonempty ∧ Realizes b E ∧ (∀ j, j ∉ S → b j = 1) ∧ (∀ j, 1 ≤ b j ∧ b j ≤ q j) ∧
    E ⊆ tupA q P S

/-- Hypotheses of the covering lemma. -/
structure CoverHyp (x n K : ℕ) (q : Fin k → ℕ) (C : Finset ℕ) : Prop where
  /-- Each `q j` is prime. -/
  prime : ∀ j, (q j).Prime
  /-- `x/2 < q j`. -/
  lower : ∀ j, x < 2 * q j
  /-- `q j ≤ n`. -/
  upper : ∀ j, q j ≤ n
  /-- The primes `q j` are distinct. -/
  inj : Function.Injective q
  /-- `8 K k ≤ J`, where `J` is the number of auxiliary primes. -/
  small : 8 * K * k ≤ (auxPrimes x).card
  /-- `160 ≤ x`. -/
  large : 160 ≤ x
  /-- `x ≤ n`. -/
  le_n : x ≤ n
  /-- `1 ≤ K`. -/
  one_le_K : 1 ≤ K
  /-- The set of multipliers is nonempty. -/
  C_nonempty : C.Nonempty
  /-- Each multiplier is a squarefree integer in `[1, n]` with prime factors at most `x/4`. -/
  C_mem : ∀ c ∈ C, 1 ≤ c ∧ Squarefree c ∧ c ≤ n ∧ ∀ p ∈ c.primeFactors, p ≤ x / 4
  /-- The cap (2): each class modulo `q j` contains at most `K |C| / q j` multipliers. -/
  C_cap : ∀ j (v : ZMod (q j)),
    q j * (C.filter (fun c : ℕ => (c : ZMod (q j)) = v)).card ≤ K * C.card

/-- An admissible distinguishing prime. -/
def DistPrime (x : ℕ) (q : Fin k → ℕ) (t : ℕ) : Prop :=
  t.Prime ∧ x < 2 * t ∧ t ≤ 2 * x ∧ ∀ j, t ≠ q j

/-- A squarefree summand with a prime factor in `T`, whose prime factors are at most `x / 2`,
in `T`, or among the `q j`. -/
def TermOK (x : ℕ) (q : Fin k → ℕ) (T : Finset ℕ) (u : ℕ) : Prop :=
  Squarefree u ∧ (∃ t ∈ T, t ∣ u) ∧ ∀ p ∈ u.primeFactors, p ≤ x / 2 ∨ p ∈ T ∨ ∃ j, p = q j

/-- `z` is a sum of at most `s` distinct summands satisfying `TermOK`, each at most `B`. -/
def ShortSum (x : ℕ) (q : Fin k → ℕ) (T : Finset ℕ) (s B z : ℕ) : Prop :=
  ∃ Zz : Finset ℕ, Zz.card ≤ s ∧ ∑ u ∈ Zz, u = z ∧ ∀ u ∈ Zz, TermOK x q T u ∧ u ≤ B

/-- The auxiliary primes `auxPrimes x` are the primes in `(x/4, x/2]`. -/
theorem mem_aux {x p : ℕ} (hp : p ∈ auxPrimes x) : x / 4 < p ∧ p ≤ x / 2 ∧ p.Prime :=
  mem_primesIoc.mp hp

/-- The elements of `multSet x` are the squarefree integers in `[1, x/4]`. -/
theorem mem_multSet {x γ : ℕ} (hγ : γ ∈ multSet x) : 1 ≤ γ ∧ γ ≤ x / 4 ∧ Squarefree γ := by
  simp only [multSet, mem_filter, mem_Icc] at hγ
  exact ⟨hγ.1.1, hγ.1.2, hγ.2⟩

/-- A product of auxiliary primes is at most `(x/2)^{|I|}`. -/
theorem prod_aux_le_pow {x : ℕ} {I : Finset ℕ} (hI : I ⊆ auxPrimes x) :
    ∏ p ∈ I, p ≤ (x / 2) ^ I.card :=
  prod_le_pow_card _ _ _ fun _ hp => (mem_aux (hI hp)).2.1

/-- A tuple in `tupA q P S` vanishes at each coordinate `j ∉ S`, since `q j ∣ aS q S I`. -/
theorem tupA_apply_of_notMem {x : ℕ} {q : Fin k → ℕ} (S : Finset (Fin k))
    {e : (j : Fin k) → ZMod (q j)} (he : e ∈ tupA q (auxPrimes x) S) {j : Fin k} (hj : j ∉ S) :
    e j = 0 := by
  obtain ⟨I, -, rfl⟩ := mem_image.mp he
  rw [resid, ZMod.natCast_eq_zero_iff, aS]
  exact Dvd.dvd.mul_right (dvd_prod_of_mem _ (mem_compl.mpr hj)) _

/-- `|multSet x| ≥ x / 20`, from the count of squarefree integers. -/
theorem le_mul_card_multSet {x : ℕ} (hx : 160 ≤ x) : (x : ℝ) ≤ 20 * (multSet x).card := by
  have h1 := card_squarefree_ge (x / 4)
  have h2 : x ≤ 5 * (x / 4) := by omega
  have h3 : (x : ℝ) ≤ 5 * ((x / 4 : ℕ) : ℝ) := by exact_mod_cast h2
  rw [multSet]
  linarith

end ShortSums
