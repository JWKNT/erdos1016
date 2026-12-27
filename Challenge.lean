module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Lattice.Nat

/-!
# Erdős problem 1016

A pancyclic graph on n vertices has a cycle of every length from 3 to n.
Its cycle of length n already uses n edges. How many extra edges must we
add to such a cycle to obtain all the shorter lengths?

Theorem 1 of *The minimum number of edges in a pancyclic graph* locates
this minimum excess within an interval of width at most four. In particular,
the iterated logarithm in the proposed lower bound is necessary.
-/

@[expose] public section

namespace Erdos1016.Palomar

/-- Minimum edge count among pancyclic simple graphs on n vertices, minus n
in the integers. The complete graph witnesses that the set is nonempty.
Each edge is counted once, and cycle lengths count edges. -/
noncomputable def h (n : ℕ) : ℤ :=
  let counts : Set ℕ := {m | ∃ G : SimpleGraph (Fin n),
    (∀ ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ Fintype.card (Fin n) →
      ∃ v : Fin n, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = ℓ) ∧
    G.edgeSet.ncard = m}
  ((sInf counts : ℕ) : ℤ) - n

/-- The binary tower starts at one and applies x ↦ 2^x exactly j times. -/
def tower (j : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[j] 1

/-- The least height whose tower reaches n. For positive n this counts
the base-two logarithms required to reach a value at most one. -/
noncomputable def logStar (n : ℕ) : ℕ := sInf {j | n ≤ tower j}

/-- Theorem 1. For every n ≥ 3 these integer bounds on the minimum excess
differ by at most four. Both ceilings are taken after the real logarithm. -/
theorem four_edge_bounds (n : ℕ) (hn : 3 ≤ n) :
    let lower : ℤ := ⌈Real.logb 2 ((n : ℝ) / 96)⌉ + logStar n
    let upper : ℤ := ⌈Real.logb 2 ((n : ℝ) / 8)⌉ + logStar n
    lower ≤ h n ∧ h n ≤ upper ∧ upper ≤ lower + 4 := by
  sorry

/-- The minimum excess equals the binary logarithm plus the iterated
binary logarithm up to an additive error bounded independently of n. -/
theorem asymptotic :
    ∃ a b : ℝ, ∀ n : ℕ, 3 ≤ n →
      Real.logb 2 n + logStar n - a ≤ h n ∧
      h n ≤ Real.logb 2 n + logStar n + b := by
  sorry

end Erdos1016.Palomar
