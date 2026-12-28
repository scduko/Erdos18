/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.FourierPow

/-!
# Prime-power blocks

A modulus `M = ∏_i p_i^{k_i}` with increasing primes, residues as tuples of coordinates modulo
the `p_i^{k_i}`, and the fibre condition `SpreadAt δ p k T`: for `1 ≤ j ≤ k`, every class modulo
`p^j` contains at most `p^{-(1-δ) j} |T|` elements of `T` (eq. (13) of the paper).
-/

@[expose] public section

open Finset

namespace ShortSums

/-- Prime-power blocks with increasing primes. -/
structure Blocks where
  /-- The number of blocks. -/
  r : ℕ
  /-- The primes `p_i`. -/
  p : Fin r → ℕ
  /-- The exponents `k_i`. -/
  k : Fin r → ℕ
  /-- Each `p_i` is prime. -/
  prime : ∀ i, (p i).Prime
  /-- The primes increase. -/
  mono : StrictMono p
  /-- Each exponent is at least `1`. -/
  pos : ∀ i, 1 ≤ k i

namespace Blocks

/-- The modulus `∏ p_i^{k_i}`. -/
def modulus (bl : Blocks) : ℕ := ∏ i, bl.p i ^ bl.k i

/-- Coordinates of an integer. -/
def coords (bl : Blocks) (z : ℤ) : (i : Fin bl.r) → ZMod (bl.p i ^ bl.k i) :=
  fun i => (z : ZMod (bl.p i ^ bl.k i))

end Blocks

/-- Eq. (13) in fibre form. -/
def SpreadAt (δ : ℝ) (p k : ℕ) (T : Finset (ZMod (p ^ k))) : Prop :=
  ∀ j ∈ Finset.Icc 1 k, ∀ v : ZMod (p ^ j),
    (((T.filter (fun t => redPow p k j t = v)).card : ℕ) : ℝ) ≤
      (p : ℝ) ^ (-(1 - δ) * (j : ℝ)) * T.card

end ShortSums
