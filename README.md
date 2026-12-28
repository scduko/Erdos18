<!--
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-->

# Short Sums of Distinct Divisors of Factorials

This is a Lean 4 formalization of Scott Duke Kominers’s *Short Sums of Distinct Divisors of Factorials*. [Paper (Hexagon 2612.05754v1)](https://hexagonmath.org/2612.05754v1)

A positive integer $N$ is **practical** if every integer from $1$ to $N$ is a sum of distinct positive divisors of $N$. For practical $N$, let $h(N)$ be the least $h$ for which every such integer can be written using at most $h$ summands. For factorials, the paper proves the sharp bound $h(n!)\asymp(\log n)^2$.

## Results

Write $`n\#`$ for the **primorial**, the product of the primes up to $n$. Theorem 1 gives affirmative answers to all three parts of [Erdős Problem 18](https://www.erdosproblems.com/18).

| Source | Result | Lean declaration in `ShortSums` |
| --- | --- | --- |
| Theorem 1 | For every $n\ge 2$ and every $N$ with $`n\#\mid N\mid n!`$, $N$ is practical and $h(N)\ll(\log n)^2$, with an absolute implied constant. | `practicalH_of_primorial_dvd_all` |
| Theorem 1 | For some $c,C>0$ and all sufficiently large $n$, $c(\log n)^2\le h(n!)\le C(\log n)^2$. | `erdos_18_kominers` |
| Erdős 18(a) | For some $C>0$, infinitely many practical $m$ satisfy $h(m)<(\log\log m)^C$. | `erdos_18a` |
| Erdős 18(b) | For every $\varepsilon>0$, $h(n!)<n^\varepsilon$ for all sufficiently large $n$. | `erdos_18b` |
| Erdős 18(c) | For some $C>0$, $h(n!)<(\log n)^C$ for all sufficiently large $n$. | `erdos_18c` |

For the [upper bound](Erdos18/UpperBound.lean), divide the target by $`F=N/(n\#)`$. The proof represents the remainder by distinct divisors of $N$ smaller than $F$ and the quotient by distinct divisors of $`n\#`$. Multiplying the latter by $F$ gives a second, disjoint set of divisors of $N$. The [lower bound](Erdos18/LowerBound.lean) counts how many integers can be represented with a given number of summands.

The factorial bound gives part (c) with $C=3$. Parts (a) and (b) follow by the reductions in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/064100a8918e62900d24066f9c66a6976d8366bb/FormalConjectures/ErdosProblems/18.lean).

Read the [five theorem statements](Challenge.lean), [their proofs](Erdos18/FormalConjectures.lean), or the [guide to the proof of Theorem 1](BLUEPRINT.md).

## Comparing the statements and proofs

[Challenge.lean](Challenge.lean) states the five results using Mathlib alone.
It restates the definitions of subset sums, practical numbers and $h(N)$ from Formal Conjectures.
The five `sorry` placeholders let a reader inspect the statements in isolation.

[Solution.lean](Solution.lean) imports the proofs in [Erdos18.FormalConjectures](Erdos18/FormalConjectures.lean).
They use the definitions from Formal Conjectures directly. The proof library and Solution
have no dependency on Challenge. Use the theorems in `ShortSums`, since the three questions
in the `Erdos18` namespace of Formal Conjectures are placeholders.

Earlier work had already answered all three questions. [formalization.yaml](formalization.yaml)
records those results, related formalizations and the use of AI in this development.

## Build and verify

With Lean installed through elan, run these commands from the repository root.

```sh
lake exe cache get
sh scripts/check_erdos18.sh
```

The [verification script](scripts/check_erdos18.sh) builds the project, checks the theorem
statements and verifies that every declaration in `Erdos18` and `Solution` uses only
`propext`, `Classical.choice` and `Quot.sound` as axioms. The build reports five expected
warnings in Challenge. To use the library, write `import Erdos18`.

For a local check before submission to Palomar, run `sh scripts/verify_comparator.sh`
on Linux with Python 3 and bubblewrap. Comparator checks that Challenge and Solution agree
on the five statements listed in [comparator.json](comparator.json) and the definitions they use.
It replays the proofs with Lean’s kernel, con-ron and NanoDa from the pinned toolchain.

## Citation and license

Scott Duke Kominers, [*Short Sums of Distinct Divisors of Factorials*](https://hexagonmath.org/2612.05754v1),
Hexagon 2612.05754v1 (2026).

If you use the Lean formalization, please also cite [this repository](https://github.com/scduko/Erdos18) and the commit you used.
[CITATION.cff](CITATION.cff) records the software and gives the paper as the preferred citation.

The formalization is licensed under the [Apache License, Version 2.0](LICENSE).
The linked paper retains its own license.
