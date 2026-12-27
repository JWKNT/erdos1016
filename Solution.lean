module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Lattice.Nat

public import Erdos1016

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

private theorem h_eq (n : ℕ) : h n = Problem1016.CommunityStatement.h n := rfl

private theorem tower_eq (j : ℕ) : tower j = Extremal.expTower j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold tower at *
    rw [Function.iterate_succ_apply', ih, Extremal.expTower]

private theorem logStar_eq (n : ℕ) : logStar n = Extremal.logStar n := by
  simp only [logStar, tower_eq]
  apply le_antisymm
  · exact Nat.sInf_le (Extremal.le_expTower_logStar n)
  · exact Extremal.logStar_min_le
      (Nat.sInf_mem (s := {j | n ≤ Extremal.expTower j}) (Extremal.exists_expTower_ge n))

/-- Theorem 1. For every n ≥ 3 these integer bounds on the minimum excess
differ by at most four. Both ceilings are taken after the real logarithm. -/
theorem four_edge_bounds (n : ℕ) (hn : 3 ≤ n) :
    let lower : ℤ := ⌈Real.logb 2 ((n : ℝ) / 96)⌉ + logStar n
    let upper : ℤ := ⌈Real.logb 2 ((n : ℝ) / 8)⌉ + logStar n
    lower ≤ h n ∧ h n ≤ upper ∧ upper ≤ lower + 4 := by
  rw [h_eq, Problem1016.community_h_eq_project_h n hn, logStar_eq]
  obtain ⟨hl, hu⟩ := pancyclic_bounds_strong n hn
  exact ⟨hl, hu, Strong.gap n hn⟩

/-- The minimum excess equals the binary logarithm plus the iterated
binary logarithm up to an additive error bounded independently of n. -/
theorem asymptotic :
    ∃ a b : ℝ, ∀ n : ℕ, 3 ≤ n →
      Real.logb 2 n + logStar n - a ≤ h n ∧
      h n ≤ Real.logb 2 n + logStar n + b := by
  obtain ⟨a, b, hab⟩ := mainTheorem_integer_excess
  refine ⟨a, b, fun n hn => ?_⟩
  rw [h_eq, logStar_eq]
  exact hab n hn

end Erdos1016.Palomar
