# The integer-grid upper bound for distinct-distance subsets (Erdős #1208) in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof that,
for every fixed $d \ge 2$,

$$F_d(n) = O(n^{1/d}),$$

where $F_d(n)$ is the least $m$ such that every set of $n$ points in $\mathbb R^d$ contains $m$
points whose pairwise distances are all different. The statement is formal-conjectures'
`Erdos1208.erdos_1208.upper_bound`, copied verbatim with its name and its definitions. The
mathematics is classical: the integer grid is the example, as noted on
[erdosproblems.com/1208](https://www.erdosproblems.com/1208). This is not the
first Lean proof of that statement: an earlier one, with the sharper planar bound, is in
[ChironTheCentaur/formal-conjectures-proofs](https://github.com/ChironTheCentaur/formal-conjectures-proofs/commit/0c2fc23ceae63de99f167479f068189a5230a8f4) (14 December 2026, Palomar [PALOMAR-2026-12-18-000057](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000057&version=1)).
The proof here was written independently. [Erdős problem #1208](https://www.erdosproblems.com/1208)
itself, the order of growth of $F_d(n)$, remains open, and this entry does not address it.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

`Challenge.lean` imports Mathlib only:

```lean
variable {X : Type*} [MetricSpace X]

def PairwiseDistinctDistances (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

open Filter
open scoped Asymptotics

namespace Erdos1208

def HasDistinctDistances {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  PairwiseDistinctDistances (S : Set (EuclideanSpace ℝ (Fin d)))

noncomputable def maxDistinctDistanceSubset {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {m | ∃ S ⊆ P, HasDistinctDistances S ∧ S.card = m}

noncomputable def F (d n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧ maxDistinctDistanceSubset P = m}

theorem erdos_1208.upper_bound (d : ℕ) (hd : 2 ≤ d) :
    (fun n => (F d n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))

end Erdos1208
```

- The definitions and the theorem are copied verbatim from google-deepmind/formal-conjectures
  at commit
  [`d736075`](https://github.com/google-deepmind/formal-conjectures/commit/d73607537dfd908c1958144d08991e4b885ad30b)
  (#4258, merged 2026-12-13): `PairwiseDistinctDistances` from
  `FormalConjecturesForMathlib/Geometry/Metric.lean`, the rest from
  `FormalConjectures/ErdosProblems/1208.lean`. These parts are unchanged on `main` at
  `747e8ae5` (2026-12-17). The theorem's `@[category research solved, AMS 52]` attribute is
  dropped, because it needs formal-conjectures' tooling. The definitions are not in Mathlib.
  They have no proof fields, so the copies in `Challenge.lean` and in
  `Erdos1208DistinctDistances/Statement.lean` elaborate to the same terms.
- `F d n` is an `sInf` over a nonempty set of naturals, because $\mathbb R^d$ has $n$-point
  sets for every $n$, so it is not a junk value: an upper bound has to exhibit an actual
  $n$-point set. `maxDistinctDistanceSubset P` is an `sSup` of a set of naturals that contains
  0 and is bounded by `P.card`.
- `=O[atTop]` (Mathlib's `Asymptotics.IsBigO`) ignores small $n$, and `(1 : ℝ) / (d : ℝ)` is a
  real exponent. The cases $d = 0, 1$ are excluded, as upstream.

## Layout

- `Challenge.lean`: the definitions and the theorem above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos1208DistinctDistances.proof d hd`.
- `Erdos1208DistinctDistances/Statement.lean`: the definitions and
  `Erdos1208DistinctDistances.statement`, whose body is the type of the theorem.
- `Erdos1208DistinctDistances/Proof.lean`: the proof (145 lines).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

1. Let $m = \lceil n^{1/d} \rceil$, so that $m^d \ge n$ and, for $n \ge 1$, $m \le 2n^{1/d}$.
   Take any $n$ points $P$ of the grid $\{0, \dots, m-1\}^d$.
2. The squared distance between two grid points is a natural number at most $dm^2$
   (`pt_dist`).
3. Let $S \subseteq P$ have pairwise distinct distances. On ordered pairs of distinct points of
   $S$, the map $(x, y) \mapsto |x - y|^2$ is at most 2-to-1 and takes at most $dm^2 + 1$
   values, so $|S|(|S| - 1) \le 2(dm^2 + 1)$ (`card_bound`).
4. Hence $|S| \le 3dm$, and $F_d(n) \le 3dm \le 6d\,n^{1/d}$ for $n \ge 1$ (`F_le`, `proof`).

This repository is a port of
[erdos1208-distinct-distances-lean](https://github.com/tunaovul/erdos1208-distinct-distances-lean)
(Lean v4.33.1, with Mathlib at the version formal-conjectures pins) to Lean v4.35.0, Mathlib
`v4.35.0` and the module system. The only changes are the module headers: every file starts
with `module`, uses `public import`, and opens `@[expose] public section`. The text of the proof
is otherwise unchanged.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`lake comparator` accepts the solution with Lean's kernel and the bundled nanoda and con-ron
kernels, and the theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`.

## Related work

- [cadamcat/distinct-distances-lean4](https://github.com/cadamcat/distinct-distances-lean4)
  (Apache-2.0) formalizes the higher-dimensional distinct-distances theorem, including an
  integer-grid construction with $O(n^{2/d})$ distinct distances; together with a counting step
  like `card_bound` it also gives this statement. Its code was not used here.
- [rjwalters/lean-genius](https://github.com/rjwalters/lean-genius) treats the planar case
  $d = 2$ in `proofs/Proofs/Erdos1208Problem.lean` and states the bounds for $F_2(n)$ as
  axioms.

## Provenance and AI use

The Lean proof was written by Claude (Anthropic) from the statement alone; the human maintainer
chose the target and approved the statement before any proving. No new mathematics is claimed.
See `formalization.yaml` for details.

## References

- P. Erdős, *Néhány geometriai problémáról* (On some geometrical problems, in Hungarian), Mat.
  Lapok 8 (1957), 86–92.
- P. Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6 (1980),
  89–115.
- [Erdős problem #1208](https://www.erdosproblems.com/1208)

## Licence

Apache-2.0 (`LICENSE`). The definitions and the statement are copied from
google-deepmind/formal-conjectures (Apache-2.0, copyright The Formal Conjectures Authors).
