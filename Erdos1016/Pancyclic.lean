import Erdos1016.Pancyclic.Core.Bounds
import Erdos1016.Pancyclic.Supporting.Contradiction
import Erdos1016.Extremal.MinimumEdgesStatement

/-! # Pancyclic bounds and their consequences

`Erdos1016.Pancyclic.Core.Bounds` proves Theorem 1 of
`paper/elementary/simplified/stronger/pancyclic.tex`.
This entry module also gives the asymptotic statement and the direct lower bound.
-/

set_option autoImplicit false
namespace Erdos1016
open Extremal Problem1016

/-- The explicit lower bound from the direct recursion. -/
theorem Direct.lower (n : ℕ) (hn : 3 ≤ n) :
    Nat.clog 2 n + logStar n ≤ h n + 8 :=
  Direct.lower_of_loss n hn Direct.loss

/-- The five-edge interval follows from Theorem 1. -/
theorem pancyclic_bounds (n : ℕ) (hn : 3 ≤ n) :
    ⌈Real.logb 2 (n : ℝ)⌉ + logStar n - 8 ≤ (h n : ℤ) ∧
    (h n : ℤ) ≤ ⌈Real.logb 2 (n : ℝ)⌉ + logStar n - 3 :=
  Strong.pancyclic_bounds_of_strong n hn (pancyclic_bounds_strong n hn)

/-- The original asymptotic statement follows with constants 8 and -2. -/
theorem mainTheorem : Problem1016.MainTheorem := by
  refine ⟨8, -2, fun n hn => ?_⟩
  obtain ⟨hl, hu⟩ := pancyclic_bounds n hn
  have hl' : (⌈Real.logb 2 (n : ℝ)⌉ : ℝ) + logStar n - 8 ≤ (h n : ℝ) := by exact_mod_cast hl
  have hu' : (h n : ℝ) ≤ (⌈Real.logb 2 (n : ℝ)⌉ : ℝ) + logStar n - 3 := by exact_mod_cast hu
  constructor
  · linarith only [hl', Int.le_ceil (Real.logb 2 (n : ℝ))]
  · linarith only [hu', Int.ceil_lt_add_one (Real.logb 2 (n : ℝ))]

/-- The same theorem with excess defined in the integers as the minimum
number of edges minus the number of vertices. -/
theorem mainTheorem_integer_excess :
    ∃ Aminus Aplus : ℝ, ∀ n : ℕ, 3 ≤ n →
      Real.logb 2 (n : ℝ) + (Extremal.logStar n : ℝ) - Aminus ≤
        Problem1016.CommunityStatement.h n ∧
      Problem1016.CommunityStatement.h n ≤
        Real.logb 2 (n : ℝ) + (Extremal.logStar n : ℝ) + Aplus :=
  Problem1016.mainTheorem_community_statement.mp mainTheorem

end Erdos1016
