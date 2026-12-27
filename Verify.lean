import Erdos1016

/-! Check the statements and the axioms of the proof of Erdős problem 1016.
Run `lake build` and then `lake env lean Verify.lean`. -/

set_option autoImplicit false
open Erdos1016 Erdos1016.Extremal

namespace Verify

/-- Count edges before subtracting the number of vertices. -/
noncomputable def minEdges (n : ℕ) : ℕ :=
  sInf {m | ∃ G : SimpleGraph (Fin n),
    (∀ ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ Fintype.card (Fin n) →
      ∃ v : Fin n, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = ℓ) ∧
    G.edgeSet.ncard = m}

noncomputable def lower (n : ℕ) : ℤ := ⌈Real.logb 2 ((n : ℝ) / 96)⌉ + logStar n
noncomputable def upper (n : ℕ) : ℤ := ⌈Real.logb 2 ((n : ℝ) / 8)⌉ + logStar n

-- Check the whole theorem type, including its hypotheses.
example : ∀ n : ℕ, 3 ≤ n →
    lower n ≤ (Problem1016.h n : ℤ) ∧ (Problem1016.h n : ℤ) ≤ upper n :=
  @pancyclic_bounds_strong

example : ∀ n : ℕ, 3 ≤ n → upper n ≤ lower n + 4 := @Strong.gap

-- Check Theorem 1 again with the graph definition above and integer subtraction.
theorem integerBounds (n : ℕ) (hn : 3 ≤ n) :
    lower n ≤ (minEdges n : ℤ) - n ∧ (minEdges n : ℤ) - n ≤ upper n := by
  change lower n ≤ Problem1016.CommunityStatement.h n ∧
    Problem1016.CommunityStatement.h n ≤ upper n
  rw [Problem1016.community_h_eq_project_h n hn]
  exact pancyclic_bounds_strong n hn

-- The rounded corollary uses the same excess.
example (n : ℕ) (hn : 3 ≤ n) :
    ⌈Real.logb 2 (n : ℝ)⌉ + (logStar n : ℤ) - 8 ≤ (minEdges n : ℤ) - n ∧
    (minEdges n : ℤ) - n ≤ ⌈Real.logb 2 (n : ℝ)⌉ + (logStar n : ℤ) - 3 := by
  have h := pancyclic_bounds n hn
  rw [← Problem1016.community_h_eq_project_h n hn] at h
  exact h

def asymptotic (h : ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ n : ℕ, 3 ≤ n →
    Real.logb 2 n + logStar n - a ≤ h n ∧ h n ≤ Real.logb 2 n + logStar n + b

example : asymptotic (fun n => Problem1016.h n) := @mainTheorem
example : asymptotic (fun n => ((minEdges n : ℤ) - n : ℤ)) := @mainTheorem_integer_excess

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in [`Erdos1016.Direct.loss,
               `Erdos1016.Nonbacktracking.DeficitTrace.normalized_even_trace_lower,
               `Erdos1016.ShortProof.fewComponentForestEstimate,
               `Erdos1016.ShortProof.mainTheorem_of_few_component_forest_estimate] do
    if env.contains name then throwError "Unexpected import of {name}"
  unless (← getConstInfo ``mainTheorem).type.isConstOf ``Problem1016.MainTheorem do
    throwError "Unexpected type of Erdos1016.mainTheorem"
  for name in [``pancyclic_bounds_strong, ``Strong.gap, ``integerBounds, ``Strong.forest,
               ``pancyclic_bounds, ``mainTheorem, ``mainTheorem_integer_excess] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on the unexpected axiom {ax}"
    logInfo m!"'{name}' depends on axioms: {axioms}"

end Verify
