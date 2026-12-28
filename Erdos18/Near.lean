/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18.Local

/-!
# Proposition 8, eq. (10)

With `T = θ n` (`θ = 10⁻⁶`) and `P₀ = (n/4)#`: for `A ∣ n!` and `0 ≤ y < A`,
`k_{A P₀}(y) ≪ (1 + log(1+y)/n) L log L`. Group the prime factors of `A` (with multiplicity) into
successive radices `≤ e^T`, each but the last `> e^T/n`; represent each nonzero digit by
`local_sumDiv` with `m = ⌊n/8⌋` (so `(2m)# ∣ P₀` and `e^T ≤ e^{m/10⁴}`) and scale by the place
value. Equivalently, repeat `SumDiv.reduce` with `M` = the next radix; only `O(1 + log(1+y)/n)`
steps have a nonzero remaining quotient.
-/

@[expose] public section

open Finset Real

namespace ShortSums

/-- The scale `T = θ n`, `θ = 10⁻⁶`. -/
noncomputable def bigT (n : ℕ) : ℝ := n / 1000000

namespace NearAux

/-- One reduction step: reduce `R` modulo a divisor `M` of `F`, writing the residue `R % M < M`
with divisors of `P`. -/
theorem step {P f F M R k : ℕ} (hP : 0 < P) (hprim : ∀ R < M, SumDiv P R f)
    (hF : F ≠ 0) (hM : M ∣ F) (hrest : SumDiv (F / M * P) (R / M) k) :
    SumDiv (F * P) R (f + k) := by
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM (Nat.pos_of_ne_zero hF)
  have hRM := Nat.mod_lt R hM0
  obtain ⟨Z, hZsub, hZsum, hZcard⟩ := hprim (R % M) hRM
  have hA : F * P ≠ 0 := mul_ne_zero hF hP.ne'
  have h := SumDiv.reduce (A := F * P) (M := M) (y := R) (k := k) hA
    (Dvd.dvd.mul_right hM P) Z ?_ ?_ ?_ ?_
  · exact SumDiv.mono h (by omega)
  · intro z hz
    have hzP := Nat.dvd_of_mem_divisors (hZsub hz)
    have hzpos := Nat.pos_of_mem_divisors (hZsub hz)
    refine ⟨Dvd.dvd.mul_left hzP F, fun hMz => ?_⟩
    have h1 : z ≤ ∑ z ∈ Z, z :=
      Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hz
    have h2 := Nat.le_of_dvd hzpos hMz
    omega
  · rw [hZsum]; exact Nat.mod_modEq R M
  · rw [hZsum]; exact Nat.mod_le R M
  · rwa [hZsum, ← Nat.div_eq_sub_mod_div, ← Nat.div_mul_right_comm hM]

/-- If `E < A` and every prime factor of `A` is at most `n`, then `A` has a divisor `A₁ ≤ E`
with `E / n < A₁` (the largest divisor of `A` that is at most `E`). -/
theorem exists_radix {E n A : ℕ} (hE : 1 ≤ E) (hpA : ∀ p, p.Prime → p ∣ A → p ≤ n)
    (hEA : E < A) : ∃ A₁, A₁ ∣ A ∧ A₁ ≤ E ∧ E / n < A₁ := by
  set A₁ := Nat.findGreatest (fun a => a ∣ A) E with hA₁def
  have hA₁A : A₁ ∣ A := Nat.findGreatest_spec (P := fun a => a ∣ A) (m := 1) hE (one_dvd A)
  have hA₁E : A₁ ≤ E := Nat.findGreatest_le E
  have hA1 : 1 ≤ A₁ := Nat.le_findGreatest (P := fun a => a ∣ A) hE (one_dvd A)
  have hQ : A / A₁ ≠ 1 := by
    intro h
    have := Nat.div_mul_cancel hA₁A
    rw [h, one_mul] at this
    omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hQ
  have hAp : A₁ * p ∣ A := by
    obtain ⟨q, hq⟩ := hpd
    refine ⟨q, ?_⟩
    rw [mul_assoc, ← hq, Nat.mul_div_cancel' hA₁A]
  have hAp' : E < A₁ * p := by
    by_contra h
    rw [not_lt] at h
    have hlt : A₁ < A₁ * p := lt_mul_of_one_lt_right (by omega) hp.one_lt
    exact Nat.findGreatest_is_greatest hlt h hAp
  have hpn : p ≤ n := hpA p hp (dvd_trans (Dvd.intro_left _ rfl) hAp)
  have hn : 0 < n := lt_of_lt_of_le hp.pos hpn
  refine ⟨A₁, hA₁A, hA₁E, ?_⟩
  rw [Nat.div_lt_iff_lt_mul hn]
  calc E < A₁ * p := hAp'
    _ ≤ A₁ * n := Nat.mul_le_mul_left _ hpn

/-- Repeated reduction: if every `R ≤ E` costs `f` and every divisor `A > E` of `N` has a divisor
`D ≤ A₁ ≤ E`, then every `y < min A (D ^ j)` costs `j f` with divisors of `A P`. -/
theorem climb {N P f E D : ℕ} (hN : N ≠ 0) (hP : 0 < P) (hprim : ∀ R ≤ E, SumDiv P R f)
    (hsplit : ∀ A, A ∣ N → E < A → ∃ A₁, A₁ ∣ A ∧ A₁ ≤ E ∧ D ≤ A₁) :
    ∀ j A, A ∣ N → ∀ y < A, y < D ^ j → SumDiv (A * P) y (j * f) := by
  intro j
  induction j with
  | zero =>
    intro A _ y _ hy
    rw [pow_zero] at hy
    have : y = 0 := by omega
    subst this
    exact sumDiv_zero _ _
  | succ j ih =>
    intro A hA y hyA hyD
    have hA0 : A ≠ 0 := by
      rintro rfl
      exact hN (zero_dvd_iff.1 hA)
    by_cases hAE : A ≤ E
    · refine SumDiv.mono
        (SumDiv.of_dvd (hprim y (by omega)) (dvd_mul_left P A) (mul_ne_zero hA0 hP.ne')) ?_
      nlinarith
    · obtain ⟨A₁, hA₁A, hA₁E, hDA₁⟩ := hsplit A hA (by omega)
      have hA₁0 : 0 < A₁ := Nat.pos_of_dvd_of_pos hA₁A (Nat.pos_of_ne_zero hA0)
      have hrest := ih (A / A₁) (dvd_trans (Nat.div_dvd_of_dvd hA₁A) hA) (y / A₁)
        (Nat.div_lt_div_of_lt_of_dvd hA₁A hyA) ?_
      · refine SumDiv.mono (step hP (fun R hR => hprim R (by omega)) hA0 hA₁A hrest) (le_of_eq ?_)
        ring
      · rw [Nat.div_lt_iff_lt_mul hA₁0]
        calc y < D ^ (j + 1) := hyD
          _ = D ^ j * D := pow_succ _ _
          _ ≤ D ^ j * A₁ := Nat.mul_le_mul_left _ hDA₁

theorem log_le_eps : ∃ X : ℝ, ∀ x ≥ X, Real.log x ≤ x / 4000000 := by
  have h := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1 / 4000000)
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 h
  refine ⟨max Y 1, fun x hx => ?_⟩
  have h1 := hY x (le_trans (le_max_left _ _) hx)
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (by linarith)] at h1
  linarith

end NearAux

/-- Every `0 ≤ y ≤ e^{4T}` is a sum of `O(L log L)` distinct divisors of `P₀ = (n/4)#`:
apply `local_sumDiv` with `m = ⌊n/8⌋`. -/
theorem local_P0 : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ y : ℕ, (y : ℝ) ≤ Real.exp (4 * bigT n) →
    SumDiv (primorial (n / 4)) y ⌊C * Real.log n * Real.log (Real.log n)⌋₊ := by
  obtain ⟨C, m₀, h⟩ := local_sumDiv
  refine ⟨|C|, 8 * (m₀ + 3), fun n hn y hy => ?_⟩
  set m := n / 8 with hmdef
  have hm : m₀ + 3 ≤ m := by omega
  have hnm : n ≤ 16 * m := by omega
  have hmn : m ≤ n := Nat.div_le_self n 8
  have hm3 : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have hnm' : (n:ℝ) ≤ 16 * m := by exact_mod_cast hnm
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hy' : (y:ℝ) ≤ Real.exp (m / 10000) := by
    refine hy.trans (Real.exp_le_exp.2 ?_)
    unfold bigT
    linarith
  have hS := h m (by omega) y hy'
  have hdvd : primorial (2 * m) ∣ primorial (n / 4) := primorial_dvd_primorial (by omega)
  refine SumDiv.mono (SumDiv.of_dvd hS hdvd (primorial_pos _).ne') (Nat.floor_le_floor ?_)
  have hlogm : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogmn : Real.log m ≤ Real.log n := Real.log_le_log (by linarith) hmn'
  have hll : 0 ≤ Real.log (Real.log m) := Real.log_nonneg hlogm
  have hllmn : Real.log (Real.log m) ≤ Real.log (Real.log n) :=
    Real.log_le_log (by linarith) hlogmn
  calc C * Real.log m * Real.log (Real.log m)
      ≤ |C| * Real.log m * Real.log (Real.log m) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (by linarith) hll)
    _ ≤ |C| * Real.log n * Real.log (Real.log n) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hlogmn hllmn hll (by linarith))
          (abs_nonneg C)

/-- **Proposition 8, eq. (10).** For large `n`, `A ∣ n!` and `0 ≤ y < A`, `y` is a sum of at most
`C (1 + log(1 + y)/n) L log L` distinct divisors of `A (n/4)#`, where `L = log n`. -/
theorem near_ordinary : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A : ℕ, A ∣ n.factorial → ∀ y < A,
    SumDiv (A * primorial (n / 4)) y
      ⌊C * (1 + Real.log (1 + y) / n) * Real.log n * Real.log (Real.log n)⌋₊ := by
  obtain ⟨C₀, n₁, hloc⟩ := local_P0
  obtain ⟨X, hX⟩ := NearAux.log_le_eps
  refine ⟨2000000 * |C₀|, max (max n₁ ⌈X⌉₊) 10000000, fun n hn A hA y hyA => ?_⟩
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnX : X ≤ n := le_trans (Nat.le_ceil X)
    (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hnbig : 10000000 ≤ n := le_trans (le_max_right _ _) hn
  have hnbig' : (10000000:ℝ) ≤ n := by exact_mod_cast hnbig
  have hnpos : 0 < n := by omega
  have hnpos' : (0:ℝ) < n := by exact_mod_cast hnpos
  set P := primorial (n / 4) with hPdef
  set L := Real.log n with hLdef
  set f := ⌊C₀ * L * Real.log L⌋₊ with hfdef
  set E := ⌊Real.exp (bigT n)⌋₊ with hEdef
  set D := E / n + 1 with hDdef
  have hT : bigT n = n / 1000000 := rfl
  have hT0 : 0 ≤ bigT n := by rw [hT]; positivity
  have hexpE : Real.exp (bigT n) < E + 1 := Nat.lt_floor_add_one _
  have hE1 : 1 ≤ E := Nat.le_floor (by simpa using Real.one_le_exp hT0)
  have hprim : ∀ R ≤ E, SumDiv P R f := fun R hR => hloc n hn₁ R (by
    calc (R:ℝ) ≤ E := by exact_mod_cast hR
      _ ≤ Real.exp (bigT n) := Nat.floor_le (Real.exp_pos _).le
      _ ≤ Real.exp (4 * bigT n) := Real.exp_le_exp.2 (by linarith))
  have hsplit : ∀ A', A' ∣ n.factorial → E < A' → ∃ A₁, A₁ ∣ A' ∧ A₁ ≤ E ∧ D ≤ A₁ := by
    intro A' hA' hEA'
    obtain ⟨A₁, h1, h2, h3⟩ := NearAux.exists_radix hE1
      (fun p hp hpd => hp.dvd_factorial.1 (dvd_trans hpd hA')) hEA'
    exact ⟨A₁, h1, h2, h3⟩
  have hDn : Real.exp (bigT n) < D * n := by
    have h1 : E < D * n := by
      rw [← Nat.div_lt_iff_lt_mul hnpos]
      omega
    have h2 : (E:ℝ) + 1 ≤ D * n := by exact_mod_cast h1
    linarith
  have hDpos : (0:ℝ) < D := by positivity
  have hlogD : (n:ℝ) / 2000000 ≤ Real.log D := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hDn
    rw [Real.log_exp, Real.log_mul hDpos.ne' hnpos'.ne'] at h1
    have h2 := hX n hnX
    rw [hT] at h1
    linarith
  have hy0 : (0:ℝ) ≤ y := Nat.cast_nonneg y
  have hy1 : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
  set j := ⌈2000000 * Real.log (1 + y) / n⌉₊ with hjdef
  have hyj : y < D ^ j := by
    have hj : 2000000 * Real.log (1 + y) / n ≤ j := Nat.le_ceil _
    have h1 : Real.log (1 + y) ≤ j * Real.log D := by
      calc Real.log (1 + y) = (2000000 * Real.log (1 + y) / n) * (n / 2000000) := by
            field_simp
        _ ≤ j * Real.log D := mul_le_mul hj hlogD (by positivity) (by positivity)
    have h2 : (1 + (y:ℝ)) ≤ (D:ℝ) ^ j := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
      exact h1
    have h3 : (y:ℝ) < (D:ℝ) ^ j := by linarith
    exact_mod_cast h3
  have hmain := NearAux.climb (Nat.factorial_ne_zero n) (primorial_pos _) hprim hsplit j A hA
    y hyA hyj
  refine SumDiv.mono hmain (Nat.le_floor ?_)
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hLL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hK : 0 ≤ |C₀| * L * Real.log L := mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hLL
  have hf : (f:ℝ) ≤ |C₀| * L * Real.log L := by
    calc (f:ℝ) ≤ (⌊|C₀| * L * Real.log L⌋₊ : ℕ) := by
          refine Nat.cast_le.2 (Nat.floor_le_floor ?_)
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self C₀) (mul_nonneg (by linarith) hLL)
      _ ≤ |C₀| * L * Real.log L := Nat.floor_le hK
  have hj' : (j:ℝ) ≤ 2000000 * Real.log (1 + y) / n + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hu : 2000000 * Real.log (1 + y) / n + 1 ≤ 2000000 * (1 + Real.log (1 + y) / n) := by
    have : 0 ≤ Real.log (1 + y) / n := by positivity
    rw [mul_div_assoc]
    linarith
  push_cast
  calc (j:ℝ) * f ≤ (2000000 * Real.log (1 + y) / n + 1) * (|C₀| * L * Real.log L) :=
        mul_le_mul hj' hf (Nat.cast_nonneg _) (by linarith)
    _ ≤ (2000000 * (1 + Real.log (1 + y) / n)) * (|C₀| * L * Real.log L) :=
        mul_le_mul_of_nonneg_right hu hK
    _ = 2000000 * |C₀| * (1 + Real.log (1 + y) / n) * L * Real.log L := by ring

end ShortSums
