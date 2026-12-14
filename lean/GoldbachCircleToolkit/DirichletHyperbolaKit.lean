import Mathlib

/-!
# Dirichlet hyperbola reordering of a divisor sum

For `f : Nat -> Nat -> M` with values in an additive commutative monoid, the sum of `f a b`
over all factorisations `a * b = n` of the integers `n` with `n <= N` has two shapes.  It is
the sum over `n` of the sums over the antidiagonal `n.divisorsAntidiagonal`, and it is also the
sum over the lattice points `(a, b)` of positive integers with `a * b <= N`.  The second
description runs over the region under the hyperbola `a * b = N`, and the identity between the
two descriptions is the bookkeeping step behind Dirichlet's hyperbola method.  The same sum is
then the nested sum over `a <= N` and `b <= N / a`.

The kits `SumBiUnionBoundKit` and `FiniteCoveringPigeonholeKit` bound sums over
`Finset.biUnion`; this kit instead reorders an exact sum over the factor pairs of every `n`.
No estimate is proved here, and no hypothesis is imposed on `f` beyond the codomain being an
additive commutative monoid, so the statements hold for `Nat`, `Int`, `Rat`, `Real` and for
every other additive commutative monoid.

## Main declarations

* `hyperbolaRegion`: the finset of pairs `(a, b)` with `1 <= a`, `1 <= b` and `a * b <= N`.
* `mem_hyperbolaRegion`: membership in that region.
* `sum_divisorsAntidiagonal_eq_sum_hyperbolaRegion`: the sum over `n` of the sums over
  `n.divisorsAntidiagonal` equals the sum over `hyperbolaRegion N`.
* `sum_hyperbolaRegion_eq_sum_div`: the same sum as the nested sum
  `sum a <= N, sum b <= N / a`.
* `sum_divisorsAntidiagonal_eq_sum_div`: the two descriptions composed.
* `sum_range_divisorsAntidiagonal_eq_sum_range_div`: the same identity with `n` and `a` running
  over `Finset.range (N + 1)`, which is the form in which the hyperbola method is usually
  applied.
* `card_hyperbolaRegion_eq_sum_div`: the number of lattice points under the hyperbola is
  `sum a <= N, N / a`.
* `sum_card_divisors_eq_sum_div`: the divisor-count identity
  `sum n <= N, n.divisors.card = sum a <= N, N / a`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

open Finset
open scoped BigOperators

namespace GoldbachCircleToolkit.DirichletHyperbola

/-- The lattice points under the hyperbola `a * b = N`: the pairs `(a, b)` of positive
integers with `a * b <= N`.  The bounds `a <= N` and `b <= N` are implied by `a * b <= N`
once both coordinates are positive, but they are kept in the definition so that the region is
a finite set without a separate boundedness argument. -/
def hyperbolaRegion (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)

/-- Membership in `hyperbolaRegion N`. -/
theorem mem_hyperbolaRegion {N : ℕ} {p : ℕ × ℕ} :
    p ∈ hyperbolaRegion N ↔ 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ p.1 * p.2 ≤ N := by
  simp [hyperbolaRegion, and_assoc]

/-- The region is empty at `N = 0`. -/
theorem hyperbolaRegion_zero : hyperbolaRegion 0 = ∅ := by
  simp [hyperbolaRegion]

/-- **The sum over the antidiagonals is the sum over the hyperbola region.**  Each
antidiagonal `n.divisorsAntidiagonal` is the fiber of the multiplication map over `n`, and the
fibers of a map to `Icc 1 N` partition a set that maps into it. -/
theorem sum_divisorsAntidiagonal_eq_sum_hyperbolaRegion {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2)
      = ∑ p ∈ hyperbolaRegion N, f p.1 p.2 := by
  have hfiber : ∀ p ∈ hyperbolaRegion N, p.1 * p.2 ∈ Icc 1 N := by
    intro p hp
    rw [mem_hyperbolaRegion] at hp
    obtain ⟨h1, -, h2, -, hle⟩ := hp
    rw [mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.mp h1) (Nat.one_le_iff_ne_zero.mp h2)), hle⟩
  have hinner : ∀ n ∈ Icc 1 N, (∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2)
      = ∑ p ∈ hyperbolaRegion N with p.1 * p.2 = n, f p.1 p.2 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn0 hnN]
    have hset : Ioc 0 N ×ˢ Ioc 0 N = Icc 1 N ×ˢ Icc 1 N := rfl
    rw [hset]
    congr 1
    rw [hyperbolaRegion, filter_filter]
    apply filter_congr
    intro p hp
    exact ⟨fun h => ⟨by rw [h]; exact hnN, h⟩, fun h => h.2⟩
  calc
    (∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2)
        = ∑ n ∈ Icc 1 N, ∑ p ∈ hyperbolaRegion N with p.1 * p.2 = n, f p.1 p.2 :=
          sum_congr rfl hinner
    _ = ∑ p ∈ hyperbolaRegion N, f p.1 p.2 :=
          sum_fiberwise_of_maps_to (s := hyperbolaRegion N) (t := Icc 1 N)
            (g := fun p : ℕ × ℕ => p.1 * p.2) hfiber (fun p => f p.1 p.2)

/-- **The hyperbola region as a nested sum.**  The inner range `b <= N / a` is the section
of the region over `a`, so summing the sections gives the sum over the region. -/
theorem sum_hyperbolaRegion_eq_sum_div {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (N : ℕ) :
    (∑ p ∈ hyperbolaRegion N, f p.1 p.2)
      = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), f a b := by
  have hstep : ∀ a ∈ Icc 1 N, (∑ b ∈ Icc 1 (N / a), f a b)
      = ∑ b ∈ Icc 1 N, if a * b ≤ N then f a b else 0 := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have ha0 : 0 < a := Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp ha1)
    have hfilter : Icc 1 (N / a) = (Icc 1 N).filter (fun b => a * b ≤ N) := by
      ext b
      simp only [mem_Icc, mem_filter]
      constructor
      · rintro ⟨hb1, hbdiv⟩
        have hba : b * a ≤ N := (Nat.le_div_iff_mul_le ha0).mp hbdiv
        refine ⟨⟨hb1, le_trans hbdiv (Nat.div_le_self N a)⟩, ?_⟩
        rwa [Nat.mul_comm a b]
      · rintro ⟨⟨hb1, -⟩, hab⟩
        refine ⟨hb1, (Nat.le_div_iff_mul_le ha0).mpr ?_⟩
        rwa [Nat.mul_comm b a]
    rw [hfilter, sum_filter]
  calc
    (∑ p ∈ hyperbolaRegion N, f p.1 p.2)
        = ∑ p ∈ (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 * p.2 ≤ N), f p.1 p.2 := rfl
    _ = ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, if p.1 * p.2 ≤ N then f p.1 p.2 else 0 :=
          sum_filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N) (fun p => f p.1 p.2)
    _ = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a * b ≤ N then f a b else 0 :=
          sum_product (Icc 1 N) (Icc 1 N)
            (fun p : ℕ × ℕ => if p.1 * p.2 ≤ N then f p.1 p.2 else 0)
    _ = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), f a b := by
          apply sum_congr rfl
          intro a ha
          exact (hstep a ha).symm

/-- **The reordering in one step.**  The sum over `n <= N` of the sums over the factor pairs of
`n` equals the nested sum over `a <= N` and `b <= N / a`. -/
theorem sum_divisorsAntidiagonal_eq_sum_div {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2)
      = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), f a b :=
  (sum_divisorsAntidiagonal_eq_sum_hyperbolaRegion f N).trans
    (sum_hyperbolaRegion_eq_sum_div f N)

/-- **The reordering with the index range `0, ..., N`.**  The forms `n <= N` and `a <= N` of the
hyperbola method include `0`; the term `n = 0` has an empty antidiagonal and the term `a = 0`
has the empty section `b <= N / 0 = 0`, so both contribute nothing. -/
theorem sum_range_divisorsAntidiagonal_eq_sum_range_div {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (N : ℕ) :
    (∑ n ∈ range (N + 1), ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2)
      = ∑ a ∈ range (N + 1), ∑ b ∈ Icc 1 (N / a), f a b := by
  have hleft : (∑ n ∈ Icc 0 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2)
      = ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2 := by
    refine (sum_subset ?_ ?_).symm
    · intro x hx
      rw [mem_Ioc] at hx
      rw [mem_Icc]
      exact ⟨Nat.zero_le x, hx.2⟩
    · intro x hxIcc hxNot
      rw [mem_Icc] at hxIcc
      rw [mem_Ioc] at hxNot
      have hx0 : x = 0 := by
        by_contra hne
        exact hxNot ⟨Nat.pos_of_ne_zero hne, hxIcc.2⟩
      subst hx0
      simp [Nat.divisorsAntidiagonal_zero]
  have hright : (∑ a ∈ Icc 0 N, ∑ b ∈ Icc 1 (N / a), f a b)
      = ∑ a ∈ Ioc 0 N, ∑ b ∈ Icc 1 (N / a), f a b := by
    refine (sum_subset ?_ ?_).symm
    · intro x hx
      rw [mem_Ioc] at hx
      rw [mem_Icc]
      exact ⟨Nat.zero_le x, hx.2⟩
    · intro x hxIcc hxNot
      rw [mem_Icc] at hxIcc
      rw [mem_Ioc] at hxNot
      have hx0 : x = 0 := by
        by_contra hne
        exact hxNot ⟨Nat.pos_of_ne_zero hne, hxIcc.2⟩
      subst hx0
      simp
  calc
    (∑ n ∈ range (N + 1), ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2)
        = ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2 := by
          rw [Nat.range_succ_eq_Icc_zero]
          exact hleft
    _ = ∑ a ∈ Ioc 0 N, ∑ b ∈ Icc 1 (N / a), f a b :=
          sum_divisorsAntidiagonal_eq_sum_div f N
    _ = ∑ a ∈ range (N + 1), ∑ b ∈ Icc 1 (N / a), f a b := by
          rw [Nat.range_succ_eq_Icc_zero]
          exact hright.symm

/-- **Counting the lattice points under the hyperbola.**  The number of pairs `(a, b)` of
positive integers with `a * b <= N` is the sum of the section lengths `N / a`. -/
theorem card_hyperbolaRegion_eq_sum_div (N : ℕ) :
    (hyperbolaRegion N).card = ∑ a ∈ Icc 1 N, N / a := by
  have h := sum_hyperbolaRegion_eq_sum_div (fun (_ _ : ℕ) => (1 : ℕ)) N
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- **The divisor-count identity.**  The number of divisors of `1, ..., N` added up is the sum
of the quotients `N / a`, the classical `sum n <= N, tau n = sum a <= N, N / a`. -/
theorem sum_card_divisors_eq_sum_div (N : ℕ) :
    (∑ n ∈ Icc 1 N, n.divisors.card) = ∑ a ∈ Icc 1 N, N / a := by
  have hone : ∀ n : ℕ, (∑ x ∈ n.divisorsAntidiagonal, (1 : ℕ)) = n.divisors.card := by
    intro n
    rw [Nat.sum_divisorsAntidiagonal (f := fun (_ _ : ℕ) => (1 : ℕ))]
    exact (Finset.card_eq_sum_ones n.divisors).symm
  have h := sum_divisorsAntidiagonal_eq_sum_div (fun (_ _ : ℕ) => (1 : ℕ)) N
  calc
    (∑ n ∈ Icc 1 N, n.divisors.card)
        = ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, (1 : ℕ) :=
          Finset.sum_congr rfl (fun n _ => (hone n).symm)
    _ = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), (1 : ℕ) := h
    _ = ∑ a ∈ Icc 1 N, N / a := by
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.card_eq_sum_ones, Nat.card_Icc]
          exact Nat.add_sub_cancel (N / a) 1

end GoldbachCircleToolkit.DirichletHyperbola
