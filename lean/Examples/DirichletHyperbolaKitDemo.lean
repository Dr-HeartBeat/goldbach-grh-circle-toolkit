import GoldbachCircleToolkit.DirichletHyperbolaKit

/-!
# Demo for `DirichletHyperbolaKit`

This file checks the boundary cases and two concrete numerical instances of the reordering
`sum n <= N, sum over the factor pairs of n` `=` `sum a <= N, sum b <= N / a`.

* `N = 0`: both sides are empty sums, and the hyperbola region is empty.
* `N = 10`: the general identity is instantiated with `f a b = a * b`, and the divisor-count
  identity is evaluated to `27` on both sides.
* A concrete membership test `(2, 5)` in `hyperbolaRegion 10`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

open Finset
open GoldbachCircleToolkit.DirichletHyperbola
open scoped BigOperators

namespace GoldbachCircleToolkit.DirichletHyperbolaDemo

/-- At `N = 0` the left-hand side of the reordering is the empty sum. -/
theorem demo_zero_left :
    (∑ n ∈ Icc 1 0, ∑ _x ∈ n.divisorsAntidiagonal, (1 : ℕ)) = 0 := by
  simp

/-- At `N = 0` the right-hand side of the reordering is the empty sum. -/
theorem demo_zero_right :
    (∑ a ∈ Icc 1 0, ∑ _b ∈ Icc 1 (0 / a), (1 : ℕ)) = 0 := by
  simp

/-- The hyperbola region is empty at `N = 0`, so any sum over it vanishes. -/
theorem demo_zero_region :
    (∑ _p ∈ hyperbolaRegion 0, (1 : ℕ)) = 0 := by
  simp [hyperbolaRegion]

/-- The kit identity itself at `N = 0`, with both sides shown to be zero. -/
theorem demo_zero_reorder :
    (∑ n ∈ Icc 1 0, ∑ _x ∈ n.divisorsAntidiagonal, (1 : ℕ))
      = ∑ a ∈ Icc 1 0, ∑ _b ∈ Icc 1 (0 / a), (1 : ℕ) :=
  sum_divisorsAntidiagonal_eq_sum_div (fun (_ _ : ℕ) => (1 : ℕ)) 0

/-- The kit identity at `N = 10` with the non-constant weight `f a b = a * b`. -/
theorem demo_reorder_ten :
    (∑ n ∈ Icc 1 10, ∑ x ∈ n.divisorsAntidiagonal, x.1 * x.2)
      = ∑ a ∈ Icc 1 10, ∑ b ∈ Icc 1 (10 / a), a * b :=
  sum_divisorsAntidiagonal_eq_sum_div (fun (a b : ℕ) => a * b) 10

/-- Concrete arithmetic: the divisor counts of `1, ..., 10` add up to `27`. -/
theorem demo_divisor_count :
    (∑ n ∈ Icc 1 10, n.divisors.card) = 27 := by
  rw [sum_card_divisors_eq_sum_div]
  decide

/-- The quotient sum gives the same number, here computed directly. -/
theorem demo_quotient_sum : (∑ a ∈ Icc 1 10, 10 / a) = 27 := by
  decide

/-- The number of lattice points under `a * b = 10` is `27`. -/
theorem demo_region_card : (hyperbolaRegion 10).card = 27 := by
  rw [card_hyperbolaRegion_eq_sum_div]
  decide

/-- A concrete membership test: `(2, 5)` lies in the region for `N = 10`. -/
theorem demo_mem_region : (2, 5) ∈ hyperbolaRegion 10 := by
  rw [mem_hyperbolaRegion]
  decide

end GoldbachCircleToolkit.DirichletHyperbolaDemo
