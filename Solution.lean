module

public import Erdos1208DistinctDistances

/-!
# The integer-grid upper bound for distinct-distance subsets (Erdős #1208): proof

The proof development is in `Erdos1208DistinctDistances/`, and
`Erdos1208DistinctDistances/Proof.lean` proves
`Erdos1208DistinctDistances.proof : Erdos1208DistinctDistances.statement`. The type of
`Erdos1208.erdos_1208.upper_bound` below is the body of `Erdos1208DistinctDistances.statement`
(`Erdos1208DistinctDistances/Statement.lean`), so the proof is that theorem applied to `d` and
`hd`. The definitions, copied from formal-conjectures, are in
`Erdos1208DistinctDistances/Statement.lean`.

Comparator checks that `Erdos1208.erdos_1208.upper_bound` has the same type here as in
`Challenge.lean`, that the definitions it uses agree, and that the proof uses only `propext`,
`Classical.choice` and `Quot.sound`.
-/

public section

open Filter
open scoped Asymptotics

namespace Erdos1208

/-- The integer-grid upper bound. See `Challenge.lean`. -/
theorem erdos_1208.upper_bound (d : ℕ) (hd : 2 ≤ d) :
    (fun n => (F d n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
  Erdos1208DistinctDistances.proof d hd

end Erdos1208
