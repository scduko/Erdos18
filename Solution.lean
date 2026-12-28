/-
Copyright 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos18

/-!
# Solution

The five theorems stated in `Challenge.lean` are proved, under the same names, in
`Erdos18/FormalConjectures.lean`:
`ShortSums.practicalH_of_primorial_dvd_all`, `ShortSums.erdos_18_kominers`,
`ShortSums.erdos_18c`, `ShortSums.erdos_18b` and `ShortSums.erdos_18a`.

That file imports `FormalConjectures/ErdosProblems/18.lean` from Formal Conjectures, so the
definitions `subsetSums`, `Nat.IsPractical` and `Erdos18.practicalH` here are the ones of Formal
Conjectures, which `Challenge.lean` restates. Comparator checks that the Challenge statements,
and every definition they use, agree with this module's constants.
-/
