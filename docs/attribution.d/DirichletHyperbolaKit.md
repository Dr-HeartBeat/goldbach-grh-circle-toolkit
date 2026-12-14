# DirichletHyperbolaKit

## Nature of the contribution

This shard proves the exact reordering behind Dirichlet's hyperbola method. For a weight
`f : Nat -> Nat -> M` with values in an additive commutative monoid, the sum of `f a b` over all
factorisations `a * b = n` of every `n <= N` is rewritten as the nested sum over `a <= N` and
`b <= N / a`. The identity is exact, holds for every `N` including `N = 0`, and imposes no
hypothesis on `f` beyond the codomain being an additive commutative monoid. Two corollaries are
included: the lattice-point count `#(hyperbolaRegion N) = sum a <= N, N / a` and the
divisor-count identity `sum n <= N, n.divisors.card = sum a <= N, N / a`.

No estimate, no asymptotic notation and no analytic hypothesis appears in the shard. The
hyperbola method's saving (the `O(sqrt N)` truncation of the region) is a consequence of this
bookkeeping plus a geometric bound on the region; only the bookkeeping is proved here.

## Sources

The proof is assembled from Mathlib lemmas only:

- `Nat.divisorsAntidiagonal_eq_prod_filter_of_le` in `Mathlib/NumberTheory/Divisors.lean`
  (around line 569): for `n != 0` and `n <= N`, the antidiagonal of `n` is the set of pairs in
  `Ioc 0 N x Ioc 0 N` whose product is `n`.
- `Nat.mem_divisorsAntidiagonal` in the same file (around line 125): membership in the
  antidiagonal means `x.1 * x.2 = n` and `n != 0`.
- `Nat.sum_divisorsAntidiagonal`: the additive form of `prod_divisorsAntidiagonal`, rewriting a
  sum over the antidiagonal as a sum over the divisors.
- `Finset.sum_fiberwise_of_maps_to` in `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean`
  (around line 263): a sum over a finset can be regrouped by the fibers of a map into a target
  finset that contains the image.
- `Finset.sum_product` in `Mathlib/Algebra/BigOperators/Group/Finset/Sigma.lean` (around line
  75): a sum over a product finset is an iterated sum.
- `Nat.le_div_iff_mul_le`, `Nat.div_le_self`, `Finset.sum_filter`, `Finset.filter_congr` and
  `Finset.filter_filter` for the section computation.

## How the proofs differ from the nearest existing material

The main identity is proved in two steps, each of which is a fiber decomposition:

1. `sum_divisorsAntidiagonal_eq_sum_hyperbolaRegion` rewrites each inner sum over
   `n.divisorsAntidiagonal` as a sum over the filter of the product finset on which
   `p.1 * p.2 = n`, using `Nat.divisorsAntidiagonal_eq_prod_filter_of_le`, and then regroups the
   outer sum by the fibers of `p |-> p.1 * p.2` with `Finset.sum_fiberwise_of_maps_to`.
2. `sum_hyperbolaRegion_eq_sum_div` rewrites the section `Icc 1 (N / a)` as
   `(Icc 1 N).filter (fun b => a * b <= N)` using `Nat.le_div_iff_mul_le`, and then evaluates the
   sum over the product finset with `Finset.sum_product`.

The nearest kits on `main` do different work:

- `lean/GoldbachCircleToolkit/ComplementaryDivisorSumKit.lean:19`
  (`sum_Ico_divisorsAntidiagonal_tail`) groups antidiagonal pairs of `n` in an interval by the
  second coordinate above a tail bound; it is a truncation device for a tail sum, not the
  positive-cone reordering proved here.
- `lean/GoldbachCircleToolkit/VaughanSumRegroupKit.lean:35` (`SumFactor.sum4_factor`) regroups a
  product of double sums for Vaughan's identity; it is not the factor-pair identity.
- `SumBiUnionBoundKit` and `FiniteCoveringPigeonholeKit` prove `sum_biUnion_le`
  (`lean/GoldbachCircleToolkit/FiniteCoveringPigeonholeKit.lean:29`), an inequality for sums over
  a union of finsets. That is an estimate, whereas this shard proves an exact equality over
  factor pairs, so neither kit duplicates this statement.

## Statements new on main

A census of the `lean/GoldbachCircleToolkit` shards found no declaration of the form
`sum over n of sum over divisorsAntidiagonal = nested sum over a and b <= N / a`, and no
declaration named `hyperbolaRegion`. The count identity
`#(hyperbolaRegion N) = sum a <= N, N / a` and the divisor-count identity
`sum n <= N, n.divisors.card = sum a <= N, N / a` are also absent from the shard set.

## Key declarations

- `hyperbolaRegion` (definition): the pairs of positive integers with `a * b <= N`.
- `mem_hyperbolaRegion`: membership test for the region.
- `hyperbolaRegion_zero`: the region is empty at `N = 0`.
- `sum_divisorsAntidiagonal_eq_sum_hyperbolaRegion`: the antidiagonal sum equals the region sum.
- `sum_hyperbolaRegion_eq_sum_div`: the region sum equals the nested sum `a <= N`, `b <= N / a`.
- `sum_divisorsAntidiagonal_eq_sum_div`: the two steps composed.
- `sum_range_divisorsAntidiagonal_eq_sum_range_div`: the form with `Finset.range (N + 1)`.
- `card_hyperbolaRegion_eq_sum_div`: the lattice-point count.
- `sum_card_divisors_eq_sum_div`: the divisor-count identity.

## Axioms

The declarations are expected to depend only on `propext`, `Classical.choice` and
`Quot.sound`, the standard Mathlib axioms; the audit output in `BUILD.md` records the
`#print axioms` result for every declaration.

## Numerical evidence

The demo file `lean/Examples/DirichletHyperbolaKitDemo.lean` checks `N = 0` (both sides empty),
`N = 10` with the non-constant weight `f a b = a * b`, the divisor count
`sum n <= 10, n.divisors.card = 27`, the quotient sum `sum a <= 10, 10 / a = 27`, the region
cardinality `#(hyperbolaRegion 10) = 27`, and the membership `(2, 5) in hyperbolaRegion 10`.

## Verification

The shard was compiled against Lean 4.36.0 and Mathlib from the pinned toolchain with
`-DautoImplicit=false -DrelaxedAutoImplicit=false`, and the demo file was compiled against the
resulting `.olean`. `main_guard.py`, `check_tool_catalog.py` and `check_links.py` were run on the
worktree. The build report is `BUILD.md` at the worktree root.

## Generation and review

Generated by an automated proving session and checked by compilation and the repository's own
guards; no `sorry`, `axiom`, `opaque`, `native_decide` or `bv_decide` occurs in the shard.
