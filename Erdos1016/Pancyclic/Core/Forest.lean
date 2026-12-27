module

public import Erdos1016.Pancyclic.Core.Links
public import Erdos1016.Pancyclic.Core.Moment
public import Erdos1016.Pancyclic.Core.Pairs
public import Erdos1016.Pancyclic.Supporting.Cycles.Selection.ShortRegionObstructions
public import Erdos1016.Pancyclic.Supporting.Reduction
public import Erdos1016.Pancyclic.Supporting.Extremal.Capacity.WitnessOutsideBound

@[expose] public section

/-! # The finite forest estimate for arbitrary marked edges -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Strong

section Forest
open FiniteMultiGraph InducedSimpleRealization Finset

/-- Each block of 800 doubles the right side. -/
theorem scale_bound (s : ℕ) (hs : 26000 ≤ s) : 7000*s ≤ 2^((s-1)/800) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 26800
    · exact le_trans (b := 2^28) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    have ht := ih (s-800) (by omega) (by omega)
    rw [show (s-1)/800 = (s-800-1)/800 + 1 by omega, pow_succ]
    omega

/-- If the forest probability were too high, the interior region K
would have both too much and too little simple-cycle weight. -/
theorem marked (G : FiniteMultiGraph) (P : Finset G.Vertex) (s : ℕ)
    (hG : G.toSimpleGraph.Connected) (hc : ∀ v, G.degree v = 3)
    (hs : 26000 ≤ s) (hlo : 2^(5*(s/2)) ≤ G.cycleRank)
    (hhi : G.cycleRank < 2^(5*(s/2)+5)) (hp : P.card ≤ 2^(s/8 + 1)) :
    G.regionForestProbability Pᶜ ≤ 1/2 + 1/(2:ℝ)^(s/8 + 1) := by
  classical
  by_contra! hq
  have hb := scale_bound s hs
  have hm (v) := (hc v).le
  obtain ⟨S, hit, hv, hd⟩ := packing G P s hG hc hs hb hlo hp hq
  obtain ⟨K, hk, hkpos, hdk, hu, hl⟩ := geometry G (P ∪ S)ᶜ s hG hc hs hb
    (long_of_hit G P S s hc hit) hv hd
  -- Enlarge the discarded set so the same short-cycle obstruction applies to K.
  have hit' (U) (hU : G.ShortCyclicRegion P (2*s) U) : (Kᶜ ∩ U).Nonempty := by
    obtain ⟨v, hv⟩ := hit U hU
    obtain ⟨hvS, hvU⟩ := mem_inter.mp hv
    exact ⟨v, mem_inter.mpr ⟨mem_compl.mpr fun h =>
      mem_compl.mp (hk h) (mem_union_right _ hvS), hvU⟩⟩
  have hP : K ⊆ Pᶜ := fun _ h => mem_compl.mpr fun he =>
    mem_compl.mp (hk h) (mem_union_left _ he)
  let A := (P ∪ Kᶜ)ᶜ
  have eq : A = K := by
    ext v
    simp only [A, mem_compl, mem_union, not_or, not_not]
    exact ⟨And.right, fun h => ⟨mem_compl.mp (hP h), h⟩⟩
  have hloop := G.retained_no_loops P Kᶜ (2*s) (by omega) hm hit'
  have hsimple := G.retained_simple P Kᶜ (2*s) (by omega) hm hit'
  let J := graph G A hloop hsimple
  have maxJ := max_degree_three G A hloop hsimple hm
  have girth := G.retained_girth P Kᶜ (2*s) hloop hsimple hm hit'
  have hvJ : J.vertexCount = K.card := (graph_vertexCount G A hloop hsimple).trans
    (congrArg Finset.card eq)
  have size : J.vertexCount ≤ 2^(5*(s/2)+6) := by
    have o := (G.marked_order_bounds ∅ hG hm (fun v _ => hc v)).2
    rw [card_empty] at o
    have hK : K.card ≤ G.vertexCount := (card_le_univ K).trans_eq (by simp [FiniteMultiGraph.Vertex])
    rw [show 5*(s/2)+6 = 5*(s/2)+5+1 by omega, pow_succ]
    omega
  have deficit : Nonbacktracking.degreeDeficit J * (2:ℝ)^(s/10) ≤ J.vertexCount := by
    rw [degreeDeficit_eq_cut G A hloop hsimple (fun v _ => hc v), hvJ, eq]
    exact hdk
  have lower := supply J s hs hb maxJ girth (hvJ.symm ▸ hkpos) size deficit
  exact (not_le_of_gt lower) (moment G P A s hloop hsimple hG hc hs hb
    (eq.symm ▸ hP) maxJ girth (eq.symm ▸ hl) hu
    ((lt_add_of_pos_right _ (by positivity)).trans hq))

end Forest

section Transport
open Finset Direct ShortProof

/-- A nonzero even word on unmarked edges projects to a nonzero even word outside W. -/
private lemma project_forest {G : PhysicalGraph} {J : FiniteMultiGraph}
    (φ : J.CycleSpace ≃ₗ[F₂] G.CycleSpace) (p : G.Edge → J.Edge)
    (coord : ∀ e, (∀ z : J.CycleSpace, (φ z).val e = z.val (p e)) ∨
      (∀ z : J.CycleSpace, (φ z).val e = 0)) (W : Finset G.Edge) :
    outsideForestProbability G W ≤ J.regionForestProbability ((W.image p).image J.src)ᶜ := by
  classical
  have hr : J.cycleRank = G.cycleRank := φ.finrank_eq
  unfold outsideForestProbability FiniteMultiGraph.regionForestProbability
  rw [hr]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn φ.symm ?_ φ.symm.injective.injOn
  intro x hx
  obtain ⟨z, rfl⟩ := φ.surjective x
  have hf := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [LinearEquiv.symm_apply_apply, J.isForestWord_iff_no_even_support]
  intro seed hsub
  have zero : (φ seed).val = 0 := by
    apply Proof.CycleSpaceForestZero.word_eq_zero_of_boundary_zero_of_forest G _ (φ seed).property
    let target := G.extendOutsideWord W (G.outsideCycleProjection W (φ z))
    have sub (e : G.Edge) (he : (φ seed).val e ≠ 0) : target e ≠ 0 := by
      rcases coord e with h | h
      · rw [h] at he
        have hbit := hsub (p e) he
        have hi : p e ∈ J.internalEdges ((W.image p).image J.src)ᶜ := by
          by_contra hn
          exact hbit (if_neg hn)
        have hn : e ∉ W := fun hw => (mem_compl.mp (mem_filter.mp hi).2.1)
          (mem_image_of_mem _ (mem_image_of_mem _ hw))
        simpa only [target, PhysicalGraph.extendOutsideWord, dif_neg hn,
          PhysicalGraph.outsideCycleProjection_apply, h, FiniteMultiGraph.restrictEdges,
          if_pos hi] using hbit
      · exact (he (h _)).elim
    let inclusion : G.selectedGraph (φ seed).val →g G.selectedGraph target :=
      { toFun := id
        map_rel' := by
          rintro _ _ ⟨e, he, h⟩
          exact ⟨e, sub e he, h⟩ }
    intro v q hq
    exact hf (q.map inclusion)
      ((SimpleGraph.Walk.map_isCycle_iff_of_injective (fun _ _ h => h)).mpr hq)
  exact congrArg Subtype.val (φ.injective ((Subtype.ext zero : φ seed = 0).trans (map_zero φ).symm))

/-- Lemma 3, allowing up to the next full power of two for the
marked edges and using the reciprocal power as the error bound. -/
theorem forest
    (G : PhysicalGraph) (W : Finset G.Edge) (s : ℕ) (hs : 26000 ≤ s)
    (hlo : 2^(5*(s/2)) ≤ G.cycleRank) (hhi : G.cycleRank < 2^(5*(s/2)+5))
    (hw : W.card ≤ 2^(s/8 + 1)) :
    outsideForestProbability G W ≤ 1/2+1/(2:ℝ)^(s/8 + 1) := by
  have eq : space G univ = G.CycleSpace := by
    ext x
    change G.boundary x = 0 ∧ (∀ e, e ∉ univ → x e = 0) ↔ G.boundary x = 0
    simp
  let f := LinearEquiv.ofEq _ _ eq
  have hr : G.restrictedCycleRank univ = G.cycleRank :=
    ((spaceEquiv G univ).symm.trans f).finrank_eq
  have hk : 2 ≤ G.restrictedCycleRank univ := by
    rw [hr]
    exact (Nat.lt_two_pow_self.trans_le hlo).le.trans' (by omega)
  obtain ⟨J, φ, p, hc, hd, hcoord⟩ := reduce G univ hk
  have hr' : J.cycleRank = G.cycleRank := (φ.trans f).finrank_eq
  apply (project_forest (φ.trans f) p (fun e => hcoord e (mem_univ _)) W).trans
  exact marked J _ s hc hd hs (hr' ▸ hlo) (hr' ▸ hhi) (card_image_le.trans (card_image_le.trans hw))

end Transport

end Erdos1016.Strong
