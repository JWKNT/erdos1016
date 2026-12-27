module

public import Erdos1016.Pancyclic.Supporting.Cycles.Counting.ClosedRunCounting
public import Erdos1016.Pancyclic.Supporting.Cycles.Geometry.CycleWalkExistence

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace Erdos1016.Nonbacktracking
open BoundaryDecay

local instance cycleWordRunLowerBoundDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Physical cycle words having a prescribed edge count. -/
abbrev CycleWordsAtLength (G : PhysicalGraph) (ℓ : ℕ) :=
  {C : G.CycleWord // BoundaryDecay.Cycle.length C = ℓ}

theorem exists_cycleWord_representation {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) :
    ∃ y : RootedSimpleCycle G ℓ, cycleWordOfWalk G y.1.2 y.2.1 = C.1 := by
  obtain ⟨u, p, hp, hword⟩ := exists_cycle_walk_of_cycleWord G C.1
  have hlen : p.length = ℓ := by
    rw [← cycleWordOfWalk_length G p hp, hword]
    exact C.2
  exact ⟨⟨⟨u, p⟩, hp, hlen⟩, hword⟩

/-- Choose one rooted simple-walk representative for each physical cycle word. -/
noncomputable def chosenRootedSimpleCycle {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) : RootedSimpleCycle G ℓ :=
  Classical.choose (exists_cycleWord_representation C)

theorem chosenRootedSimpleCycle_word {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) :
    cycleWordOfWalk G (chosenRootedSimpleCycle C).1.2
      (chosenRootedSimpleCycle C).2.1 = C.1 :=
  Classical.choose_spec (exists_cycleWord_representation C)

end Erdos1016.Nonbacktracking
end
