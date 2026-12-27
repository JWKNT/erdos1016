import Erdos1016.Pancyclic

/-! Check the two bounds in the paper with excess defined by integer subtraction.
Run with `lake env lean audits/Pancyclic.lean` after building Erdos1016.Pancyclic. -/

open Erdos1016

example (n : ℕ) (hn : 3 ≤ n) :
    ⌈Real.logb 2 ((n : ℝ) / 96)⌉ + (Extremal.logStar n : ℤ) ≤
      (Problem1016.CommunityStatement.minPancyclicEdges n : ℤ) - n ∧
    (Problem1016.CommunityStatement.minPancyclicEdges n : ℤ) - n ≤
      ⌈Real.logb 2 ((n : ℝ) / 8)⌉ + (Extremal.logStar n : ℤ) := by
  simpa only [← Problem1016.community_h_eq_project_h n hn, Problem1016.CommunityStatement.h]
    using pancyclic_bounds_strong n hn

example (n : ℕ) (hn : 3 ≤ n) :
    ⌈Real.logb 2 (n : ℝ)⌉ + (Extremal.logStar n : ℤ) - 8 ≤
      (Problem1016.CommunityStatement.minPancyclicEdges n : ℤ) - n ∧
    (Problem1016.CommunityStatement.minPancyclicEdges n : ℤ) - n ≤
      ⌈Real.logb 2 (n : ℝ)⌉ + (Extremal.logStar n : ℤ) - 3 := by
  simpa only [← Problem1016.community_h_eq_project_h n hn, Problem1016.CommunityStatement.h]
    using pancyclic_bounds n hn

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in [`Erdos1016.Nonbacktracking.DeficitTrace.normalized_even_trace_lower,
               `Erdos1016.ShortProof.fewComponentForestEstimate,
               `Erdos1016.ShortProof.mainTheorem_of_few_component_forest_estimate] do
    if env.contains name then throwError "Unexpected dependency on {name}"

#print axioms Erdos1016.Strong.forest
#print axioms Erdos1016.Strong.gap
#print axioms Erdos1016.Direct.loss
#print axioms Erdos1016.pancyclic_bounds_strong
#print axioms Erdos1016.pancyclic_bounds
#print axioms Erdos1016.mainTheorem
#print axioms Erdos1016.mainTheorem_integer_excess
