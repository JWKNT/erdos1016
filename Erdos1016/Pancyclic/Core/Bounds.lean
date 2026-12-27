module

public import Erdos1016.Pancyclic.Core.Recursion

@[expose] public section

/-! # The minimum number of edges in a pancyclic graph

The construction supplies the upper bound. The finite forest estimate in
`Strong.forest` permits the exact halving in `Strong.recursion`.
Theorem 1 combines the two bounds. See `Strong.gap` for their difference.
-/

set_option autoImplicit false
namespace Erdos1016
open Extremal Problem1016

/-- Theorem 1. The two rounded endpoints differ by at most four. -/
theorem pancyclic_bounds_strong (n : ℕ) (hn : 3 ≤ n) :
    ⌈Real.logb 2 ((n : ℝ) / 96)⌉ + logStar n ≤ (h n : ℤ) ∧
    (h n : ℤ) ≤ ⌈Real.logb 2 ((n : ℝ) / 8)⌉ + logStar n := by
  apply Strong.bounds_of_recursion n hn
  intro j hj G L hl hr
  have hrec := Strong.recursion j hj G L hl hr
  linarith only [hrec, show (0:ℝ) ≤ 2^(G.cycleRank/2) by positivity]

end Erdos1016
