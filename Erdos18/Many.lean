/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Near

/-!
# Lemma 10: many short sums below `B`

For `L^{-1/3} ≤ β ≤ 1` and `T/2 ≤ log B ≤ T` there is `S ⊆ [1, B]` with
`log |S| ≥ (1 - β/240) log B` (`δ/20` with `δ = β/12`), each element a sum of `O(L log(2/β))`
distinct divisors of `P₀ = (n/4)#`.

Proof: `x = n/8`, `C` = squarefree integers `≤ x/4` (`K = 20`), `Q` the longest initial segment of
the primes in `(x/2, x]` with `∏Q ≤ B/n⁵`; `exists_family_partial` with `η = β/1200` and primes
`t ∈ (x, 2x]` (`2x = n/4`). The sums are `≤ 2sxn∏Q < B` and have more than `M'/2` distinct residues
modulo `M'`; `log(∏Q/M') ≤ η k L ≤ 2η log B` and `log ∏Q = log B - O(L)`.
-/

@[expose] public section


open Finset Real

namespace ShortSums

namespace ManyAux

/-- Removing `0` loses at most one element. -/
theorem card_le_filter_add_one (Sig : Finset ℕ) :
    Sig.card ≤ (Sig.filter (fun z => 1 ≤ z)).card + 1 := by
  have : Sig ⊆ insert 0 (Sig.filter (fun z => 1 ≤ z)) := by
    intro z hz
    rcases Nat.eq_zero_or_pos z with rfl | hz0
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.2 ⟨hz, hz0⟩)
  exact (card_le_card this).trans (card_insert_le _ _)

/-- `log (2400 / β) ≤ 12 log (2 / β)` for `0 < β ≤ 1`. -/
theorem log_div_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Real.log (2 / (β / 1200)) ≤ 12 * Real.log (2 / β) := by
  have hlog2β : Real.log 2 ≤ Real.log (2 / β) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hβ0]; linarith)
  have hlog1200 : Real.log 1200 ≤ 11 * Real.log 2 := by
    have : Real.log ((2 : ℝ) ^ 11) = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [← this]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [show 2 / (β / 1200) = 1200 * (2 / β) by rw [div_div_eq_mul_div]; ring,
    Real.log_mul (by norm_num) (by positivity)]
  linarith

/-- The final count: the nonzero sums number at least `M' / 4`, and
`log M' ≥ log M₀ - |Rᶜ| log n ≥ (1 - β/600) log B - 6 log n`. -/
theorem final_count {M' M₀ B n r k : ℕ} {β : ℝ} (Sig : Finset ℕ)
    (hcount : M' < 2 * (Sig.image (fun z : ℕ => (z : ZMod M'))).card) (hM' : 0 < M')
    (hM₀ : 0 < M₀) (hn : 1 ≤ n) (hM₀M' : M₀ ≤ M' * n ^ r) (hR : (r : ℝ) ≤ β / 1200 * k)
    (hkL : (k : ℝ) * Real.log n ≤ 2 * Real.log M₀) (hM₀B : Real.log M₀ ≤ Real.log B)
    (hBM : Real.log B < 6 * Real.log n + Real.log M₀)
    (hβB : 400 * (6 * Real.log n + 2) ≤ β * Real.log B) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hB : 0 < Real.log B) (hL : 1 ≤ Real.log n) :
    (1 - β / 240) * Real.log B ≤ Real.log (Sig.filter (fun z => 1 ≤ z)).card := by
  have hM'S : M' ≤ 2 * (Sig.filter (fun z => 1 ≤ z)).card + 1 := by
    have h1 := card_le_filter_add_one Sig
    have h2 : (Sig.image (fun z : ℕ => (z : ZMod M'))).card ≤ Sig.card := card_image_le
    omega
  have hlogM₀M' : Real.log M₀ ≤ Real.log M' + r * Real.log n := by
    have h1 : (M₀ : ℝ) ≤ (M' : ℝ) * (n : ℝ) ^ r := by exact_mod_cast hM₀M'
    have h2 := Real.log_le_log (by exact_mod_cast hM₀) h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rwa [Real.log_mul (by exact_mod_cast hM'.ne') (by positivity), Real.log_pow] at h2
  have hRc : (r : ℝ) * Real.log n ≤ 2 * (β / 1200) * Real.log B := by
    have h1 := mul_le_mul_of_nonneg_right hR (by linarith : (0 : ℝ) ≤ Real.log n)
    have h2 : β / 1200 * k * Real.log n ≤ β / 1200 * (2 * Real.log B) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hlogM' : (1 - β / 240) * Real.log B + 2 ≤ Real.log M' := by
    linarith
  have hM'2 : 2 ≤ M' := by
    by_contra hlt
    have h1 : (M' : ℝ) ≤ 1 := by exact_mod_cast (show M' ≤ 1 by omega)
    have h2 := Real.log_nonpos (Nat.cast_nonneg _) h1
    have h3 : 0 ≤ (1 - β / 240) * Real.log B := mul_nonneg (by linarith) hB.le
    linarith
  have hS4 : M' ≤ 4 * (Sig.filter (fun z => 1 ≤ z)).card := by omega
  have hSpos : 0 < (Sig.filter (fun z => 1 ≤ z)).card := by omega
  have h1 : Real.log M' ≤ Real.log 4 + Real.log (Sig.filter (fun z => 1 ≤ z)).card := by
    rw [← Real.log_mul (by norm_num) (by exact_mod_cast hSpos.ne')]
    exact Real.log_le_log (by exact_mod_cast hM') (by exact_mod_cast hS4)
  have h4 : Real.log 4 < 2 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  linarith

/-- The longest initial segment of the primes in `(x/2, x]` with `n⁵ ∏ ≤ B`; adding the next
prime would exceed `B`. -/
theorem exists_segment {n x B : ℕ} (hn : 1 ≤ n) (hxn : x ≤ n) (hn5B : n ^ 5 ≤ B)
    (hbig : ¬ (∏ p ∈ primesIoc (x / 2) x, p ≤ B)) :
    ∃ m, m ≤ x ∧ n ^ 5 * ∏ p ∈ primesIoc (x / 2) m, p ≤ B ∧
      B < n ^ 6 * ∏ p ∈ primesIoc (x / 2) m, p := by
  set h := x / 2 with hhdef
  have hhx : h ≤ x := Nat.div_le_self x 2
  set m := Nat.findGreatest (fun m => n ^ 5 * ∏ p ∈ primesIoc h m, p ≤ B) x with hm
  have hPh : n ^ 5 * ∏ p ∈ primesIoc h h, p ≤ B := by
    have : primesIoc h h = ∅ := by
      ext p; simp only [mem_primesIoc, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.prod_empty, mul_one]
    exact hn5B
  have hPm : n ^ 5 * ∏ p ∈ primesIoc h m, p ≤ B :=
    Nat.findGreatest_spec (P := fun m => n ^ 5 * ∏ p ∈ primesIoc h m, p ≤ B) hhx hPh
  have hmx : m ≤ x := Nat.findGreatest_le x
  have hmx' : m < x := by
    rcases hmx.lt_or_eq with h1 | h1
    · exact h1
    exfalso
    rw [h1] at hPm
    exact hbig (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hPm)
  have hPm1 : ¬ (n ^ 5 * ∏ p ∈ primesIoc h (m + 1), p ≤ B) :=
    Nat.findGreatest_is_greatest (P := fun m => n ^ 5 * ∏ p ∈ primesIoc h m, p ≤ B)
      (by omega) hmx'
  refine ⟨m, hmx, hPm, ?_⟩
  have h1 := prod_primesIoc_succ_le h m
  calc B < n ^ 5 * ∏ p ∈ primesIoc h (m + 1), p := not_le.mp hPm1
    _ ≤ n ^ 5 * ((m + 1) * ∏ p ∈ primesIoc h m, p) := Nat.mul_le_mul_left _ h1
    _ ≤ n ^ 5 * (n * ∏ p ∈ primesIoc h m, p) := by gcongr; omega
    _ = n ^ 6 * ∏ p ∈ primesIoc h m, p := by ring

/-- Enumerating a finite set of primes in `(x/2, x]`. -/
theorem exists_enum {x : ℕ} (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ x < 2 * p ∧ p ≤ x) :
    ∃ q : Fin Q.card → ℕ, (∀ j, (q j).Prime ∧ x < 2 * q j ∧ q j ≤ x) ∧
      Function.Injective q ∧ ∏ j, q j = ∏ p ∈ Q, p := by
  refine ⟨fun j => Q.orderEmbOfFin rfl j, fun j => hQ _ (Q.orderEmbOfFin_mem rfl j),
    (Q.orderEmbOfFin rfl).injective, ?_⟩
  conv_rhs => rw [← Q.image_orderEmbOfFin_univ rfl]
  rw [prod_image (fun a _ b _ h => (Q.orderEmbOfFin rfl).injective h)]

/-- `k log n ≤ 2 log ∏ q j` when every `q j ≥ √n`. -/
theorem card_mul_log_le {k n : ℕ} {q : Fin k → ℕ} (hq : ∀ j, 0 < q j ∧ n ≤ q j * q j)
    (hn : 1 ≤ n) : (k : ℝ) * Real.log n ≤ 2 * Real.log ((∏ j, q j : ℕ) : ℝ) := by
  have hlogq : ∀ j, Real.log n ≤ 2 * Real.log (q j) := fun j => by
    have h1 : (n : ℝ) ≤ (q j : ℝ) * q j := by exact_mod_cast (hq j).2
    have hq0 : (0 : ℝ) < q j := by exact_mod_cast (hq j).1
    have h2 := Real.log_le_log (by exact_mod_cast hn) h1
    rw [Real.log_mul hq0.ne' hq0.ne'] at h2
    linarith
  rw [Nat.cast_prod, Real.log_prod (fun j _ => by exact_mod_cast (hq j).1.ne'), mul_sum]
  have := Finset.card_nsmul_le_sum univ (fun j => 2 * Real.log (q j)) (Real.log n)
    (fun j _ => hlogq j)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

/-- The hypotheses of the covering lemma, with `C` the squarefree integers `≤ x/4`. -/
theorem coverHyp_of {k x n : ℕ} {q : Fin k → ℕ} (hq : ∀ j, (q j).Prime ∧ x < 2 * q j ∧ q j ≤ x)
    (hinj : Function.Injective q) (hsmall : 8 * 20 * k ≤ (auxPrimes x).card) (hx : 160 ≤ x)
    (hxn : x ≤ n) : CoverHyp x n 20 q (multSet x) := by
  have hC20 : x ≤ 20 * (multSet x).card := by
    have h := le_mul_card_multSet hx
    exact_mod_cast h
  exact
    { prime := fun j => (hq j).1
      lower := fun j => (hq j).2.1
      upper := fun j => (hq j).2.2.trans hxn
      inj := hinj
      small := hsmall
      large := hx
      le_n := hxn
      one_le_K := by norm_num
      C_nonempty := ⟨1, by
        simp only [multSet, mem_filter, mem_Icc]
        exact ⟨⟨le_rfl, by omega⟩, squarefree_one⟩⟩
      C_mem := fun c hc => by
        obtain ⟨h1, h2, h3⟩ := mem_multSet hc
        exact ⟨h1, h3, by omega, fun p hp => (Nat.le_of_mem_primeFactors hp).trans h2⟩
      C_cap := fun j v => by
        have hcard : ((multSet x).filter (fun c : ℕ => (c : ZMod (q j)) = v)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          obtain ⟨ha, hav⟩ := mem_filter.1 ha
          obtain ⟨hb, hbv⟩ := mem_filter.1 hb
          have ha' := mem_multSet ha
          have hb' := mem_multSet hb
          have hlt : x / 4 < q j := by have := (hq j).2.1; omega
          have := (ZMod.natCast_eq_natCast_iff' a b (q j)).1 (hav.trans hbv.symm)
          rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        calc q j * _ ≤ q j * 1 := Nat.mul_le_mul_left _ hcard
          _ ≤ 20 * (multSet x).card := by have := (hq j).2.2; omega }

/-- A short sum of admissible terms is at most `B` and is a sum of at most `s` distinct divisors
of `(n/4)#`. -/
theorem sumDiv_of_shortSum {k x n s M₀ B z : ℕ} {q : Fin k → ℕ} {T : Finset ℕ}
    (hz : ShortSum x q T s (2 * x * n * M₀) z) (hT : ∀ t ∈ T, t ≤ 2 * x) (hq : ∀ j, q j ≤ x)
    (hx : 2 * x ≤ n / 4) (hsx : s ≤ x) (hxn : x ≤ n) (hn : 2 ≤ n) (hB : n ^ 5 * M₀ ≤ B) :
    z ≤ B ∧ SumDiv (primorial (n / 4)) z s := by
  obtain ⟨Zz, hZc, hZs, hZ⟩ := hz
  refine ⟨?_, Zz, ?_, hZs, hZc⟩
  · rw [← hZs]
    have h1 : s * (2 * x * n) ≤ n * (2 * n * n) := by
      gcongr; omega
    have h2 : n * (2 * n * n) ≤ n ^ 5 := by
      have : 2 ≤ n * n := le_trans hn (Nat.le_mul_of_pos_left n (by omega))
      calc n * (2 * n * n) = 2 * (n * n * n) := by ring
        _ ≤ (n * n) * (n * n * n) := Nat.mul_le_mul_right _ this
        _ = n ^ 5 := by ring
    calc ∑ u ∈ Zz, u ≤ Zz.card * (2 * x * n * M₀) := by
          rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun u hu => (hZ u hu).2
      _ ≤ s * (2 * x * n * M₀) := Nat.mul_le_mul_right _ hZc
      _ = s * (2 * x * n) * M₀ := by ring
      _ ≤ n ^ 5 * M₀ := Nat.mul_le_mul_right _ (h1.trans h2)
      _ ≤ B := hB
  · intro u hu
    obtain ⟨⟨hsq, -, hpf⟩, -⟩ := hZ u hu
    refine Nat.mem_divisors.2
      ⟨dvd_primorial_of_squarefree hsq fun p hp => ?_, (primorial_pos _).ne'⟩
    rcases hpf p hp with h1 | h1 | ⟨j, rfl⟩
    · omega
    · have := hT p h1; omega
    · have := hq j; omega

end ManyAux

open ManyAux in
/-- **Lemma 10.** For large `n`, `L^{-1/3} ≤ β ≤ 1` and `T/2 ≤ log B ≤ T`, where `L = log n` and
`T = bigT n`, there is a set `S ⊆ [1, B]` with `log |S| ≥ (1 - β/240) log B` whose elements are
sums of at most `C₃ L log (2/β)` distinct divisors of `(n/4)#`. -/
theorem many : ∃ C₃ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ β : ℝ,
    Real.log n ^ (-(1 / 3 : ℝ)) ≤ β → β ≤ 1 → ∀ B : ℕ,
    bigT n / 2 ≤ Real.log B → Real.log B ≤ bigT n →
    ∃ S : Finset ℕ, (∀ z ∈ S, 1 ≤ z ∧ z ≤ B ∧
        SumDiv (primorial (n / 4)) z ⌊C₃ * Real.log n * Real.log (2 / β)⌋₊) ∧
      (1 - β / 240) * Real.log B ≤ Real.log S.card := by
  obtain ⟨X₁, hX₁⟩ := eventually_sum_log_primesIoc (1 / 2) 1 (by norm_num) (by norm_num)
  obtain ⟨X₂, hX₂⟩ := eventually_card_primesIoc_ge (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨X₃, hX₃⟩ := eventually_card_primesIoc_ge 1 2 (by norm_num) (by norm_num)
  obtain ⟨X₄, hX₄⟩ := LocalAux.eventually_log_cube (c := 1 / 10 ^ 10) (by norm_num)
  refine ⟨156, max (8 * max (max X₁ X₂) X₃) (max X₄ 2000),
    fun n hn β hβ hβ1 B hB1 hB2 => ?_⟩
  have hnX : 8 * max (max X₁ X₂) X₃ ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : X₄ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2000 : 2000 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hM₁ : X₁ ≤ max (max X₁ X₂) X₃ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM₂ : X₂ ≤ max (max X₁ X₂) X₃ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM₃ : X₃ ≤ max (max X₁ X₂) X₃ := le_max_right _ _
  set x := n / 8 with hxdef
  have hx1 : X₁ ≤ x := by omega
  have hx2 : X₂ ≤ x := by omega
  have hx3 : X₃ ≤ x := by omega
  have hx8 : 8 * x ≤ n := by omega
  have hx8' : n < 8 * x + 8 := by omega
  have hx160 : 160 ≤ x := by omega
  have hxn : x ≤ n := by omega
  have hnr : (2000 : ℝ) ≤ n := by exact_mod_cast hn2000
  have hxr8 : 8 * (x : ℝ) ≤ n := by exact_mod_cast hx8
  have hxr8' : (n : ℝ) < 8 * x + 8 := by exact_mod_cast hx8'
  have hxr : (160 : ℝ) ≤ x := by exact_mod_cast hx160
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL3 : Real.log n ^ 3 ≤ n / 10 ^ 10 := by
    rw [div_eq_inv_mul, ← one_div]; exact hX₄ n hn4
  have hL2 : Real.log n ^ 2 ≤ Real.log n ^ 3 := by
    have := mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ Real.log n ^ 2)
    linarith
  have hLL2 : Real.log n ≤ Real.log n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hL1 (by linarith : (0 : ℝ) ≤ Real.log n)
    linarith
  have hlogx : Real.log x ≤ Real.log n := Real.log_le_log (by linarith) (by exact_mod_cast hxn)
  have hlogx0 : 0 < Real.log x := Real.log_pos (by linarith)
  -- `β ≥ 1 / log n`
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hβ
  have hβL : 1 ≤ β * Real.log n := by
    have h1 : Real.log n ^ (-1 : ℝ) ≤ Real.log n ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 := mul_le_mul_of_nonneg_right (h1.trans hβ) (by linarith : (0 : ℝ) ≤ Real.log n)
    rwa [inv_mul_cancel₀ (by linarith)] at h2
  -- `B`
  have hT : bigT n = n / 1000000 := rfl
  rw [hT] at hB1 hB2
  have hlB0 : 0 < Real.log B := by
    have : (0 : ℝ) < n / 1000000 := by positivity
    linarith
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hlB0; exact absurd hlB0 (lt_irrefl 0)
    · exact h
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have hn5B : n ^ 5 ≤ B := by
    have h1 : Real.log ((n ^ 5 : ℕ) : ℝ) ≤ Real.log B := by
      push_cast
      rw [Real.log_pow]
      push_cast
      linarith
    exact_mod_cast (Real.log_le_log_iff (by positivity) hBr).1 h1
  -- the initial segment `Q` and the moduli `q j`
  have hbig : ¬ (∏ p ∈ primesIoc (x / 2) x, p ≤ B) := by
    intro hle
    have hS := (hX₁ x hx1).1
    rw [floor_half, floor_one_mul] at hS
    have hlog : ∑ p ∈ primesIoc (x / 2) x, Real.log p ≤ Real.log B := by
      rw [← log_prod_cast _ (fun p hp => (mem_primesIoc.mp hp).2.2.ne_zero)]
      exact Real.log_le_log (by exact_mod_cast prod_primesIoc_pos _ x) (by exact_mod_cast hle)
    linarith
  obtain ⟨m, hmx, hPm, hBM⟩ := exists_segment (by omega) hxn hn5B hbig
  obtain ⟨q, hqmem, hinj, hprod⟩ := exists_enum (x := x) (primesIoc (x / 2) m) fun p hp => by
    obtain ⟨h1, h2, h3⟩ := mem_primesIoc.mp hp
    exact ⟨h3, by omega, by omega⟩
  rw [← hprod] at hPm hBM
  set M0 := ∏ j, q j with hM0def
  have hM0pos : 0 < M0 := prod_pos fun j _ => (hqmem j).1.pos
  have hkL := card_mul_log_le (n := n) (q := q) (fun j => ⟨(hqmem j).1.pos, by
    have h1 := (hqmem j).2.1
    have h2 : n < 16 * q j := by omega
    have h3 : 16 ≤ q j := by omega
    exact h2.le.trans (Nat.mul_le_mul_right _ h3)⟩) (by omega)
  have hM0B : M0 ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hPm
  have hlogM0B : Real.log M0 ≤ Real.log B :=
    Real.log_le_log (by exact_mod_cast hM0pos) (by exact_mod_cast hM0B)
  have hlogBM : Real.log B < 6 * Real.log n + Real.log M0 := by
    have h1 : (B : ℝ) < (n : ℝ) ^ 6 * M0 := by exact_mod_cast hBM
    have h2 := Real.log_lt_log hBr h1
    rw [Real.log_mul (by positivity) (by exact_mod_cast hM0pos.ne'), Real.log_pow] at h2
    push_cast at h2
    linarith
  have hsmall : 8 * 20 * (primesIoc (x / 2) m).card ≤ (auxPrimes x).card := by
    have hJ := hX₂ x hx2
    rw [floor_quarter, floor_half] at hJ
    change _ ≤ ((auxPrimes x).card : ℝ) at hJ
    rw [div_le_iff₀ (by positivity)] at hJ
    have h0 : ((primesIoc (x / 2) m).card : ℝ) * Real.log x ≤
        (primesIoc (x / 2) m).card * Real.log n :=
      mul_le_mul_of_nonneg_left hlogx (Nat.cast_nonneg _)
    have h1 : (160 * (primesIoc (x / 2) m).card : ℝ) * (4 * Real.log x) ≤
        (1 / 2 - 1 / 4) * x := by
      linarith
    have : ((160 * (primesIoc (x / 2) m).card : ℕ) : ℝ) ≤ (auxPrimes x).card := by
      push_cast
      exact le_of_mul_le_mul_right (h1.trans hJ) (by positivity)
    exact_mod_cast this
  have hq := coverHyp_of (n := n) hqmem hinj hsmall hx160 hxn
  -- the covering lemma with `η = β / 1200`
  have hη : 0 < β / 1200 := by positivity
  obtain ⟨s, hs, R, hR, hfam⟩ := exists_family_partial hq (β / 1200) hη (by linarith)
  have hlogη := log_div_le hβ0 hβ1
  have hs156 : (s : ℝ) ≤ 156 * Real.log n * Real.log (2 / β) := by
    have := mul_le_mul_of_nonneg_left hlogη (show 0 ≤ 13 * Real.log n by positivity)
    linarith
  have hsL : (s : ℝ) ≤ 31200 * Real.log n ^ 2 := by
    have h1 : Real.log (2 / (β / 1200)) ≤ 2400 * Real.log n := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 / (β / 1200) by positivity)
      have h3 : 2 / (β / 1200) ≤ 2400 * Real.log n := by
        rw [div_div_eq_mul_div, div_le_iff₀ hβ0]
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 13 * Real.log n by positivity)
    linarith
  -- the primes `t ∈ (x, 2x]`
  have hsT : s ≤ (primesIoc x (2 * x)).card := by
    have hT2 := hX₃ x hx3
    rw [floor_one_mul, floor_two_mul, div_le_iff₀ (by positivity)] at hT2
    have h2 : (s : ℝ) * (4 * Real.log x) ≤ (31200 * Real.log n ^ 2) * (4 * Real.log n) :=
      mul_le_mul hsL (by linarith) (by positivity) (by positivity)
    have h1 : (s : ℝ) * (4 * Real.log x) ≤ (2 - 1) * x := by linarith
    have : (s : ℝ) ≤ (primesIoc x (2 * x)).card :=
      le_of_mul_le_mul_right (h1.trans hT2) (by positivity)
    exact_mod_cast this
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsT
  have hTmem : ∀ t ∈ T, x < t ∧ t ≤ 2 * x ∧ t.Prime := fun t ht => mem_primesIoc.mp (hTsub ht)
  have hT : ∀ t ∈ T, DistPrime x q t := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hTmem t ht
    refine ⟨h3, by omega, h2, fun j hj => ?_⟩
    have := (hqmem j).2.2
    omega
  have hsx : s ≤ x := by
    have hsub : T ⊆ Ioc x (2 * x) := fun t ht => mem_Ioc.2 ⟨(hTmem t ht).1, (hTmem t ht).2.1⟩
    have := card_le_card hsub
    rw [Nat.card_Ioc] at this
    omega
  obtain ⟨Sig, hSig, hcount⟩ := hfam T hT hTcard.ge
  refine ⟨Sig.filter (fun z => 1 ≤ z), fun z hz => ?_, ?_⟩
  · obtain ⟨hzSig, hz1⟩ := mem_filter.1 hz
    obtain ⟨hzB, hzS⟩ := sumDiv_of_shortSum (hSig z hzSig) (fun t ht => (hTmem t ht).2.1)
      (fun j => (hqmem j).2.2) (by omega) hsx hxn (by omega) hPm
    exact ⟨hz1, hzB, SumDiv.mono hzS (Nat.le_floor hs156)⟩
  · have hM0M' : M0 ≤ (∏ j ∈ R, q j) * n ^ (Rᶜ).card := by
      rw [hM0def, ← prod_mul_prod_compl R q]
      exact Nat.mul_le_mul_left _
        (prod_le_pow_card _ _ _ fun j _ => (hqmem j).2.2.trans hxn)
    have hβB : 400 * (6 * Real.log n + 2) ≤ β * Real.log B := by
      have h1 : Real.log B ≤ β * Real.log B * Real.log n := by
        have := mul_le_mul_of_nonneg_left hβL hlB0.le
        linarith
      have h2 : 400 * (6 * Real.log n + 2) * Real.log n ≤ β * Real.log B * Real.log n := by
        linarith
      exact le_of_mul_le_mul_right h2 (by linarith)
    exact final_count Sig hcount (prod_pos fun j _ => (hqmem j).1.pos) hM0pos
      (by omega) hM0M' hR hkL hlogM0B hlogBM hβB hβ0 hβ1 hlB0 hL1

end ShortSums
