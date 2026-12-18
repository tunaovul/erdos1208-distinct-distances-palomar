/-
`PairwiseDistinctDistances`, `Erdos1208.HasDistinctDistances`,
`Erdos1208.maxDistinctDistanceSubset`, `Erdos1208.F` and the theorem
`Erdos1208.erdos_1208.upper_bound` below are copied verbatim from
google-deepmind/formal-conjectures, commit d73607537dfd908c1958144d08991e4b885ad30b, files
`FormalConjecturesForMathlib/Geometry/Metric.lean` (Copyright 2025 The Formal Conjectures Authors)
and `FormalConjectures/ErdosProblems/1208.lean` (Copyright 2026 The Formal Conjectures Authors),
both unchanged in these parts on `main` at 747e8ae5135dcbcf00a1092f13b6eceac30f0358 (Apache
License 2.0).
-/
module

public import Mathlib

/-!
# The integer-grid upper bound for distinct-distance subsets (Erdős Problem #1208): statement

For `d ≥ 2` let `F d n` be the least `m` such that every set of `n` points in `ℝ^d` contains `m`
points with pairwise distinct distances. Erdős Problem #1208 asks for the order of growth of
`F d n` for fixed `d`, which is open. The integer grid gives the upper bound:

* `Erdos1208.erdos_1208.upper_bound`: for every `d ≥ 2`, `F d n = O(n^{1/d})`.

## Conventions

* The theorem is formal-conjectures' `Erdos1208.erdos_1208.upper_bound` (tagged
  `research solved`), copied verbatim with its name, without the `@[category research solved,
  AMS 52]` attribute, which needs formal-conjectures' tooling. The definitions are
  formal-conjectures' and are not in Mathlib, so they are restated here in the same source form.
  They have no proof fields. Comparator checks that they are the same terms as the copies used by
  the proof.
* `PairwiseDistinctDistances A`: equal distances between pairs of distinct points of `A` come
  from the same unordered pair. `Erdos1208.maxDistinctDistanceSubset P` is the largest size of
  such a subset of `P` (an `sSup` of a set of naturals that contains `0` and is bounded by
  `P.card`), and `Erdos1208.F d n` is the least value of it over the `n`-point sets in
  `EuclideanSpace ℝ (Fin d)` (an `sInf` over a nonempty set, so not a junk value).
* `d = 0, 1` are excluded, as upstream. `=O[atTop]` is Mathlib's `Asymptotics.IsBigO` along
  `atTop` and ignores small `n`; `(1 : ℝ) / (d : ℝ)` is a real exponent (`Real.rpow`).
* The type of the theorem is the body of the proposition `Erdos1208DistinctDistances.statement`
  in `Erdos1208DistinctDistances/Statement.lean`, which the proof development proves.
-/

@[expose] public section

section

variable {X : Type*} [MetricSpace X]

/-- A set `A` in a metric space has *pairwise distinct distances* if any two pairs of distinct
points of `A` realising the same distance are equal as unordered pairs: whenever
`x, y, z, w ∈ A` with `x ≠ y`, `z ≠ w` and `dist x y = dist z w`, then `{x, y} = {z, w}`. -/
def PairwiseDistinctDistances (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

end

open Filter
open scoped Asymptotics

namespace Erdos1208

/-- A finite set has distinct distances if equal distances between pairs of distinct points
determine the same unordered pair. -/
def HasDistinctDistances {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  PairwiseDistinctDistances (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Largest cardinality of a distinct-distance subset of $P$. -/
noncomputable def maxDistinctDistanceSubset {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {m | ∃ S ⊆ P, HasDistinctDistances S ∧ S.card = m}

/-- Minimum, over all $n$-point sets in $\mathbb{R}^d$, of the largest cardinality of a
distinct-distance subset. -/
noncomputable def F (d n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧ maxDistinctDistanceSubset P = m}

/--
The integer grid gives $F_d(n) \ll n^{1/d}$ for $d \geq 2$
[erdosproblems.com/1208].
-/
theorem erdos_1208.upper_bound (d : ℕ) (hd : 2 ≤ d) :
    (fun n => (F d n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  sorry

end Erdos1208
