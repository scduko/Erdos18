# Proof guide for Erdős Problem 18

The Lean proof follows Scott Duke Kominers’s
[*Short Sums of Distinct Divisors of Factorials*](https://hexagonmath.org/2612.05754v1).
The table links Lean modules and declarations to numbered results in the [paper](https://hexagonmath.org/pdf/2612.05754v1).
[Challenge.lean](Challenge.lean) states the two conclusions of Theorem 1 and the three
questions from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/064100a8918e62900d24066f9c66a6976d8366bb/FormalConjectures/ErdosProblems/18.lean).
The [final proofs](Erdos18/FormalConjectures.lean) use the definitions in that pinned file.

## Scope

For sufficiently large `n` the library proves both
`h(N) ≪ (log n)²` for `n# ∣ N ∣ n!` (`sumDiv_of_primorial_dvd`) and `h(n!) ≫ (log n)²`
(`sumDiv_factorial_lower`). `practicalH_of_primorial_dvd_all` extends the upper bound to every
`n ≥ 2`, covering small `n` by the greedy argument (Lemma 6).
The final module derives `erdos_18_kominers` and `erdos_18c` from these, and
`erdos_18b`, `erdos_18a` from `erdos_18c` by the reductions in Formal Conjectures.

The proof uses the first assertion of Proposition 2 with `a = 10⁻⁴`, the bound for `h(n#)` in
Proposition 7 and equation (10) of Proposition 8. The estimate for fixed `ε` in Proposition 2,
the sharper bound for individual targets in Proposition 7 and equation (11) of Proposition 8
are outside the scope of this formalization.

Write `P = n#`, `F = N/P`, `L = log n`, `T = bigT n = n/10⁶` and `P₀ = (n/4)#`.
For Lemmas 9–11, take `L^{-1/3} ≤ β ≤ 1`, `δ = β/12`, `g = ⌈3 n^{1-β}⌉` and
`T/2 ≤ log B ≤ T`. In Lemma 9, `B ∣ n!`, each prime dividing `B` lies in `[n^β,n/4]`,
and the `20` distinct primes `t_i` lie in `(n/2,n]`. For this range of `β` and sufficiently
large `n`, the Lean proof of Lemma 10 needs only the size condition on `B`.

## Proof modules in dependency order

All declarations below are in the `ShortSums` namespace.

| Module | Result | Paper |
|---|---|---|
| [`Defs`](Erdos18/Defs.lean) | `SumDiv`, `fiber`, `Realizes`, `HasShape`, `wt`, `tvExcess`, `sumset`, `avg`, `primesIoc` | §1, §3, §4 |
| [`Basic`](Erdos18/Basic.lean) | `SumDiv` API, reduction step `SumDiv.reduce`, floor and log estimates | §2 (opening) |
| [`Greedy`](Erdos18/Greedy.lean) | `TwoDense`, 2-density of primorials by Bertrand’s postulate, greedy representation | Lemma 6 (`greedy`) |
| [`PrimeEstimates`](Erdos18/PrimeEstimates.lean) | `θ(x) ~ x` consequences, prime counts and products in `(a x, b x]`, squarefree count | §2, prime number theorem |
| [`PrimeSums`](Erdos18/PrimeSums.lean) | `∑_{p≤u} log p/(p-1) ≤ 16 log u` for `u ≥ 2` and `card(𝒞) ≥ 2n/K` for large `n` | §§2, 9 |
| [`Trees`](Erdos18/Trees.lean) | `Realizes` API, a family of at least `card(A)` realized shapes, `prune`, projections `exists_proj_realizes` | (7), Lemma 5 (`prune`) |
| [`Fourier`](Erdos18/Fourier.lean) | `avg_tvExcess_le` bounds the average total variation excess at a prime | Lemma 4, Fourier estimate |
| [`FourierPow`](Erdos18/FourierPow.lean) | `avg_tvExcess_le_primePow` uses the fibre bounds `α`, `ρ` modulo each `p^j` | Lemma 4, prime powers |
| [`Hybrid`](Erdos18/Hybrid.lean) | `hybrid` combines coordinate estimates for sets of a given shape | Lemma 4, hybrid argument |
| [`Iterate`](Erdos18/Iterate.lean) | potential argument for `iterate_partial` (`s ≤ 13 L log(2/η)`), `iterate_full` | Lemma 3 |
| [`CoverDefs`](Erdos18/CoverDefs.lean), [`CoverStep`](Erdos18/CoverStep.lean), [`Cover`](Erdos18/Cover.lean) | covering lemma with a general multiplier set `C` (`CoverHyp`) and coverage by two families (`exists_sum_modEq`) | Lemma 3, (5) |
| [`Local`](Erdos18/Local.lean) | For large `m`, `local_sumDiv` represents each `0 ≤ y ≤ e^{m/10⁴}` as a sum of `O(log m log log m)` distinct divisors of `(2m)#` | Proposition 2, first assertion |
| [`Primorial`](Erdos18/Primorial.lean) | `primorial_sumDiv` proves `h(n#) ≪ L²` by stages `((1-ε)x, x]` with leftover primes `Q₀` | Proposition 7, first assertion |
| [`Near`](Erdos18/Near.lean) | For `A ∣ n!` and `0 ≤ y < A`, `near_ordinary` represents `y` using `O((1 + log(1+y)/n) L log L)` divisors of `A P₀` | Proposition 8, (10) |
| [`Many`](Erdos18/Many.lean) | At least `B^{1-β/240}` integers in `[1,B]` are sums of `O(L log(2/β))` distinct divisors of `P₀` | Lemma 10 (`many`) |
| [`Blocks`](Erdos18/Blocks.lean), [`Trim`](Erdos18/Trim.lean) | digits modulo prime powers and a subset of prescribed shape in a coset of `U` | Lemma 11 (`trim`), (13) |
| [`Atom`](Erdos18/Atom.lean) | The probability of a residue class for the multipliers `C` | (16) (`atom`) |
| [`CosetSums`](Erdos18/CosetSums.lean) | `Σ` covers a coset of `Uℤ/UMℤ` with `UM ∣ B` and `log M ≥ T/8` | Lemma 9 (`cosetsums`), (15) |
| [`Representatives`](Erdos18/Representatives.lean) | representatives modulo `D₀ ∣ F` with `O(L²)` summands | Lemma 12 (`representatives`), see below |
| [`UpperBound`](Erdos18/UpperBound.lean) | `h(N) ≪ L²` for `n# ∣ N ∣ n!`, by `SumDiv.reduce` modulo `D₀` and then `F` | Theorem 1 (upper bound) |
| [`LowerBound`](Erdos18/LowerBound.lean) | `N ≤ (τ(N)+1)^h`, `log (τ(n!) + 1) ≪ n/L`, so `h(n!) ≫ L²` | Theorem 1 (lower bound) |
| [`FormalConjectures`](Erdos18/FormalConjectures.lean) | `practicalH_of_primorial_dvd_all`, `erdos_18_kominers` and `erdos_18a`–`c` | Theorem 1 and Erdős Problem 18 |

## Mathematical details of the general lemmas

### Greedy (`Greedy`)

`TwoDense A :↔ ∀ 1 ≤ u ≤ A, ∃ d ∣ A, d ≤ u < 2d`.

* `TwoDense A` and `p ≤ 2A` imply `TwoDense (A p)`. For `u ≤ A` apply `TwoDense A`.
  For `A < u < p` take `d = A` since `u < p ≤ 2A`. In the remaining case, `u ≥ p`.
  Apply `TwoDense A` to `v = ⌊u/p⌋ ∈ [1,A]` to obtain `d' ∣ A` with `d' ≤ v < 2d'`.
  Then `d = d'p ≤ u < p(v+1) ≤ 2pd'`.
* If the prime support of `A` is an initial segment of the primes, use strong induction, removing
  the largest prime `p`. If `p ∤ A/p` and `p > 2`, let `r` be the largest prime below `p`. Bertrand
  (`Nat.exists_prime_lt_and_le_two_mul`) gives `p ≤ 2r ≤ 2(A/p)`.
* In the greedy step take `d ∣ A` with `d ≤ u < 2d` and recurse on `u - d < d`, `u - d < u/2`.

### Trees, pruning and projections (`Trees`)

For a nonempty finite set `A` of `k`-tuples, define `𝓑(A)` recursively by the first coordinate.
`(b₀, b') ∈ 𝓑(A) ↔ 1 ≤ b₀ ≤ #{h : b' ∈ 𝓑(A_h)}` (`A_h = fiber A h`), with `𝓑(A) = {()}` for
`k = 0` and `A ≠ ∅`. For this recursively defined family, `|𝓑(A)| = ∑_{b'} #{h : b' ∈ 𝓑(A_h)} = ∑_h |𝓑(A_h)| = ∑_h |A_h| = |A|`.
The Lean theorem `exists_realizing_family` only requires a family with at least `|A|` members.
Every `b ∈ 𝓑(A)` is realized by a subset of `A`. To see this, choose `b₀` heads and realize `b'` in each
fibre (`realizes_biUnion_cons`). Also `1 ≤ b_j ≤ n_j := #(A.image (· j))`.

For any integer `K ≥ 1` write `w(m) = (wt K m)⁻² = min(1, K²/m²)` for `m ≥ 1`.
Set `σ_j = 1` when `n_j ≤ 1` and `σ_j = 2K` otherwise. Then `∑_{m=1}^{n_j} w(m) ≤ σ_j`,
since `∑_{m>K} K²/m² ≤ K`. Summing the products of weights over `𝓑(A)` gives at most
`∏_j σ_j`, so some `b` satisfies `∏_j w(b_j) ≤ (∏_j σ_j) / |A|`.

For a strictly increasing `e : Fin r → Fin k`, keep all choices at coordinates `e i`
and one choice elsewhere after each prefix. The projection realizes `b ∘ e`.

### Fourier estimate (`Fourier`, `FourierPow`)

Let `q ≥ 1` and let each `T_i` be a nonempty subset of `ℤ/qℤ`. Write
`φ_T(a) = ∑_{t∈T} ψ(a t)` with `ψ = ZMod.stdAddChar`. Parseval gives `∑_a |φ_T(a)|² = q |T|`.
For fixed coefficients `c_i`, let `n(v)` count tuples in `∏ T_i` with `∑ c_i h_i = v`.
Character orthogonality gives

`q ∑_v n(v)² = ∑_a ∏_i |φ_{T_i}(c_i a)|²`.

The zero frequency contributes `N²`, where `N = ∏ |T_i|`. With `μ(v) = n(v)/N`,
Cauchy–Schwarz gives `tvExcess ≤ ∑_v |μ(v) - 1/q| ≤ √(q ∑_v μ(v)² - 1)`.

For prime `q`, choose the `c_i` independently and uniformly from nonempty finite sets
`Γ_i` of integers. Suppose `Pr(c_i ≡ v mod q) ≤ ρ_i` for every `i` and every residue `v`.
Assume also that every element of `Γ₀` is a unit modulo `q`. For each `a ≠ 0`,
multiplication by `a` permutes the residues, so the trivial bound and Parseval give

`avg_{c_i} |φ_{T_i}(c_i a)|² ≤ min(|T_i|², ρ_i q |T_i|)`.

For the first factor, multiplication by `c₀` permutes the nonzero frequencies. Hence
`∑_{a≠0} |φ_{T₀}(c₀ a)|² ≤ q |T₀|` for every `c₀ ∈ Γ₀`. Bound the other factors first,
sum over `a` and use `avg √X ≤ √(avg X)`.

For `q = p^ℓ`, group the nonzero frequencies by additive order `p^j`. They are
`a = p^(ℓ-j) u` with `u` a unit modulo `p^j`. Again every `c₀` must be a unit.
Here `α_i(j)` and `ρ_i(j)` bound the largest residue probabilities modulo `p^j` for
uniform draws from `T_i` and `Γ_i`, respectively. Parseval at this level bounds the sum
of squared character sums by `p^j α_i(j) |T_i|²`, or by `p^j α_i(j)` after normalizing
the character sums by `|T_i|`.

### Hybrid (`Hybrid`)

At each prefix choose the next head uniformly from the available heads. For uniform trees
this gives the uniform law on leaves. Induction on `k` gives an error function satisfying `∀ c, 1 - Err c ≤ |sumset c E| / |G|` with
`avg_c Err ≤ ∑ β`. Take `Err(c) = tvExcess(c, heads) + avg_{h ∈ ∏ heads} Err_h(c)`. The fibre of
`sumset c E` over `y` contains `cons y '' sumset c (fibers at h)` for each `h` with `∑ c_i h_i = y`.
With `F(y) ∈ [0,1]` the fibre density and `μ` the law of `∑ c_i h_i`,
`F/q ≥ μ F - max(0, μ - 1/q)`. The statement is for sets `E i` of shape `P i` (`HasShape`). The
bound `β j` is assumed for all head sets satisfying `P i j`. Uniform trees are the case
`P i j T ↔ |T| = b i j` (`Realizes.hasShape`).

## Differences from the paper

* The paper takes `K ≥ 16` in Section 2. The more general `iterate_full` assumes `K ≥ 2`.
  The explicit bound can fail for `K = 1`. With `k = 1`, `L = 100`, `J = 8` and weight
  `log 2` per summand the bound allows `s ≤ 1 + 900 log(3/2) < 414` summands,
  but reaching weight `3L` takes `s ≥ 300/log 2 > 432`.
* `trim` assumes `B > 1`. In Lean, `Real.log 0 = 0`, so the logarithmic size hypothesis
  alone would allow `B = 1` and `S = ∅`. The paper already imposes `log B ≥ T/2 > 0`.
* In `Primorial` the invariant on the leftover primes is `|Q₀| log x ≤ 5εx` in place of
  `|Q₀| ≤ 4εx/L`, which survives the use of the prime count `4εx/log x` near `x = √n`.
* In `Atom`, the case `D ≥ n` uses `r = ⌊log_n D⌋` and a double-counting bound applied twice
  (with `r = 1` and with this `r`), then a geometric mean.
* In `CosetSums`, shifting `S` down by one puts its elements in `[0,B)`.
* In `Representatives`, take `Φ(0) = 0` and `Φ(β) = β(1 + log(2/β))` for `β > 0`.
  For `0 ≤ β' ≤ β` and `β > 0`, the inequality
  `Φ(β) - Φ(β') ≥ (β - β') log(2/β)` makes the sum telescope.
* Lemma 12 requires each summand to be smaller than `D₀` or divisible by a prime
  above `n/2`. The Lean theorem `representatives` omits this condition. In the proof
  of Theorem 1, deleting the terms of `W` divisible by `D₀` preserves its residue
  and keeps the remaining terms disjoint from the multiples of `D₀` used for the
  quotient. The proof applies `SumDiv.reduce` first modulo `D₀` for `y`, then modulo
  `F` for `R = F z + y`. The terms representing `y` are all smaller than `F`.
  Within `representatives`, the primes `t_i` distinguish terms from different steps.
