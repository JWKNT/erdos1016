module

public import Erdos1016.Pancyclic.Supporting.Encoding
public import Erdos1016.Pancyclic.Supporting.Graph.ConnectedHubExtension
public import Erdos1016.Pancyclic.Supporting.ExactMaximumSupport.CubicReduction.CubicCore
public import Erdos1016.Pancyclic.Supporting.Graph.Cubicization.IncidenceRealization
public import Erdos1016.Pancyclic.Supporting.Circuits

@[expose] public section

/-! # Transport of edge coordinates to a cubic multigraph -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

section Hub

/-- Joining components by bridges preserves every original edge coordinate. -/
theorem hub (G : PhysicalGraph) (E : Finset G.Edge) :
    ∃ (J : PhysicalGraph) (φ : J.CycleSpace ≃ₗ[F₂] space G E),
      J.IsConnected ∧ ∀ e ∈ E, ∃ q : J.Edge, ∀ z : J.CycleSpace, (φ z).val e = z.val q := by
  let H := G.restrictPhysical E
  refine ⟨H.connectByHub, H.hubCycleSpaceEquiv.symm.trans
    ((G.restrictPhysicalCycleEquiv E).trans (spaceEquiv G E).symm),
    H.connectByHub_connected, ?_⟩
  intro e he
  let f : H.Edge := (G.restrictedEdgeEquiv E).symm ⟨e, he⟩
  refine ⟨H.hubOldEdgeEmbedding f, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := H.hubCycleSpaceEquiv.surjective z
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change G.extendWord E (G.restrictPhysicalWordEquiv E x.val) e =
    (H.liftHubCycleSpaceLinear x).val (H.hubOldEdgeEmbedding f)
  simp [PhysicalGraph.extendWord, he, PhysicalGraph.liftHubCycleSpaceLinear,
    PhysicalGraph.restrictPhysicalWordEquiv, f]
  exact (H.liftHubWord_edge x.val f).symm

end Hub

section Suppress

open ExactMaximumSupport.CubicReduction ShortProof.CycleCore ShortProof.MarkedCorridors
open Proof.CompressedRouteDecomposition

/-- Each suppressed corridor carries a single bit on the cycle space. -/
theorem suppress (G : PhysicalGraph) (hc : G.IsConnected) (hk : 2 ≤ G.cycleRank)
    (hd : ∀ v, 2 ≤ G.degree v ∧ G.degree v ≤ 3) :
    ∃ (J : FiniteMultiGraph) (φ : J.CycleSpace ≃ₗ[F₂] G.CycleSpace) (p : G.Edge → J.Edge),
      J.toSimpleGraph.Connected ∧ (∀ v, J.degree v = 3) ∧
      ∀ (z : J.CycleSpace) (e : G.Edge), (φ z).val e = z.val (p e) := by
  classical
  let P := cubicVertices G
  have hP : P.Nonempty := cubicVertices_nonempty G hc (fun v => (hd v).1) (fun v => (hd v).2) hk
  have hD (v : G.Vertex) (_ : v ∉ P) : G.degree v = 2 ∨ G.degree v = 3 := by
    have := hd v
    omega
  let J := graph G P hc hP hD
  have cover (e : G.Edge) : ∃ q : J.Edge, e ∈ (routes G P hc hP hD).support q :=
    (compressedCorridorDecomposition _ (partition_nonempty G P hc hP hD)
      (partition_endpoints G P hc hP hD)).physical_edge_coverage e
  choose p hp using cover
  refine ⟨J, (cycleSpaceEquiv G P hc hP hD).trans (physicalMultigraphEquiv G).symm,
    p, connected G P hc hP hD, ?_, fun z e => cycleSpaceEquiv_apply_of_mem G P hc hP hD z _ e (hp e)⟩
  intro v
  rw [degree_preserved]
  simpa only [Proof.PhysicalDegreeTwoCoreComponents.protectedOrBranch, P, cubicVertices,
    Finset.union_self, Finset.mem_filter, Finset.mem_univ, true_and] using
    vertexMap_retained G P hc hP hD v

end Suppress

section Reduce

open ShortProof ShortProof.CycleCore Nonbacktracking.FiniteTwoCore

private theorem prune (G : PhysicalGraph) (hc : G.IsConnected) (hk : 2 ≤ G.cycleRank)
    (hd : ∀ v, G.degree v ≤ 3) :
    ∃ (J : FiniteMultiGraph) (φ : J.CycleSpace ≃ₗ[F₂] G.CycleSpace) (p : G.Edge → J.Edge),
      J.toSimpleGraph.Connected ∧ (∀ v, J.degree v = 3) ∧
      ∀ e, (∀ z : J.CycleSpace, (φ z).val e = z.val (p e)) ∨
           (∀ z : J.CycleSpace, (φ z).val e = 0) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : G.CycleSpace, x ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < G.cycleRank by omega)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun h => hx (Subtype.ext h))
  have hs := nonzero_edge_in_core G x a ha
  have hK := physical_connected G hc ⟨G.src a, hs.1⟩
  obtain ⟨J, f, q, hj, h3, hq⟩ := suppress (corePhysical G) hK
    (by rw [cycleRank_preserved]; exact hk)
    (fun v => ⟨maximalPhysicalCore_minDegree G v, maximalPhysicalCore_degree_le_three G hd v⟩)
  let p (e : G.Edge) := if he : G.src e ∈ core G ∧ G.dst e ∈ core G then
      q (edgeLabels G ⟨e, he⟩) else q (edgeLabels G ⟨a, hs⟩)
  refine ⟨J, f.trans (physicalCycleEquiv G).symm, p, hj, h3, fun e => ?_⟩
  by_cases he : G.src e ∈ core G ∧ G.dst e ∈ core G
  · left
    intro z
    have h := physicalCycleEquiv_edge G ((physicalCycleEquiv G).symm (f z))
      (edgeLabels G ⟨e, he⟩)
    rw [LinearEquiv.apply_symm_apply, hq] at h
    simpa only [p, dif_pos he, edgeBack, Equiv.symm_apply_apply, LinearEquiv.trans_apply] using h.symm
  · right
    intro z
    by_contra h
    exact he (nonzero_edge_in_core G _ e h)

/-- Join by bridges, split incidence rows, prune and suppress. Every original
edge coordinate is either a cubic edge coordinate or identically zero. -/
theorem reduce (G : PhysicalGraph) (E : Finset G.Edge) (hk : 2 ≤ G.restrictedCycleRank E) :
    ∃ (J : FiniteMultiGraph) (φ : J.CycleSpace ≃ₗ[F₂] space G E) (p : G.Edge → J.Edge),
      J.toSimpleGraph.Connected ∧ (∀ v, J.degree v = 3) ∧
      ∀ e ∈ E, (∀ z : J.CycleSpace, (φ z).val e = z.val (p e)) ∨
                (∀ z : J.CycleSpace, (φ z).val e = 0) := by
  classical
  obtain ⟨H, f, hc, hf⟩ := hub G E
  have hr : H.cycleRank = G.restrictedCycleRank E := (f.trans (spaceEquiv G E)).finrank_eq
  obtain ⟨J, g, p, hj, h3, hp⟩ := prune (IncidencePaths.physical H ∅)
    (IncidencePaths.physical_connected H ∅ hc)
    (by rw [IncidencePaths.physical_cycleRank, hr]; exact hk)
    (IncidencePaths.physical_degree_le_three H ∅)
  haveI : Nonempty H.Edge := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < E.card by have := rank_le_card G E; omega)
    exact ⟨(hf e he).choose⟩
  choose! q hq using hf
  refine ⟨J, (g.trans (IncidencePaths.physicalCycleSpaceEquiv H ∅)).trans f,
    fun e => p (IncidencePaths.edgeLabels H ∅ (Sum.inr (q e))), hj, h3, fun e he => ?_⟩
  simp only [LinearEquiv.trans_apply, hq e he, IncidencePaths.physicalCycleSpaceEquiv_original_edge]
  exact hp _

end Reduce

section Transport
open Finset

/-- Original edge coordinates on the cubic model. Unused coordinates may be zero. -/
structure Model (G : PhysicalGraph) (E : Finset G.Edge) (J : FiniteMultiGraph) where
  φ : J.CycleSpace ≃ₗ[F₂] space G E
  p : G.Edge → J.Edge
  coord : ∀ e ∈ E, (∀ z : J.CycleSpace, (φ z).val e = z.val (p e)) ∨
    (∀ z : J.CycleSpace, (φ z).val e = 0)

namespace Model
variable {G : PhysicalGraph} {E : Finset G.Edge} {J : FiniteMultiGraph} (M : Model G E J)

def lift (D : Finset G.Edge) : Submodule F₂ J.EdgeWord :=
  ((space G D).comap ((space G E).subtype.comp M.φ.toLinearMap)).map J.CycleSpace.subtype

lemma le (D : Finset G.Edge) : M.lift D ≤ J.CycleSpace := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

lemma mem (D : Finset G.Edge) (z : J.CycleSpace) :
    z.val ∈ M.lift D ↔ (M.φ z).val ∈ space G D := by
  constructor
  · rintro ⟨x, hx, he⟩
    exact (show x = z from Subtype.ext he) ▸ (show (M.φ x).val ∈ space G D from hx)
  · exact fun h => ⟨z, h, rfl⟩

def restrict {D : Finset G.Edge} (h : D ⊆ E) : M.lift D ≃ₗ[F₂] space G D where
  toFun z := ⟨(M.φ ⟨z.val, M.le D z.property⟩).val, (M.mem D _).mp z.property⟩
  invFun x := ⟨(M.φ.symm ⟨x.val, space_mono G h x.property⟩).val, by
    rw [M.mem, LinearEquiv.apply_symm_apply]; exact x.property⟩
  left_inv z := Subtype.ext (congrArg (fun x : J.CycleSpace => x.val) (M.φ.symm_apply_apply ⟨z.val, M.le D z.property⟩))
  right_inv x := Subtype.ext (congrArg (fun x : space G E => x.val)
    (M.φ.apply_symm_apply ⟨x.val, space_mono G h x.property⟩))
  map_add' z w := Subtype.ext (congrArg (fun x : space G E => x.val)
    (map_add M.φ ⟨z.val, M.le D z.property⟩ ⟨w.val, M.le D w.property⟩))
  map_smul' a z := Subtype.ext (congrArg (fun x : space G E => x.val) (map_smul M.φ a ⟨z.val, M.le D z.property⟩))

lemma closed (D : Finset G.Edge) (x : J.EdgeWord) (hx : x ∈ J.CycleSpace)
    (hs : ∀ e, e ∉ active J (M.lift D) → x e = 0) : x ∈ M.lift D := by
  classical
  apply (M.mem D ⟨x, hx⟩).mpr
  refine ⟨(M.φ ⟨x, hx⟩).property.1, fun e he => ?_⟩
  by_cases he' : e ∈ E
  · rcases M.coord e he' with h | h
    · rw [h]
      apply hs
      intro hact
      obtain ⟨_, ⟨z, hz, rfl⟩, hn⟩ := (mem_filter.mp hact).2
      exact hn ((h z).symm.trans ((show (M.φ z).val ∈ space G D from hz).2 e he))
    · exact h _
  · exact (M.φ ⟨x, hx⟩).property.2 e he'

def reps (S : Finset G.Edge) : Finset J.Edge := by
  classical
  exact (S.filter fun e => ∀ z : J.CycleSpace, (M.φ z).val e = z.val (M.p e)).image M.p

lemma reps_card (S : Finset G.Edge) : (M.reps S).card ≤ S.card :=
  card_image_le.trans (card_filter_le _ _)

lemma agrees {S : Finset G.Edge} (hS : S ⊆ E) {x y : J.CycleSpace}
    (he : ∀ e ∈ M.reps S, x.val e = y.val e) :
    ∀ e ∈ S, (M.φ x).val e = (M.φ y).val e := by
  intro e h
  rcases M.coord e (hS h) with h' | h'
  · rw [h', h']
    exact he _ (mem_image_of_mem _ (mem_filter.mpr ⟨h, h'⟩))
  · rw [h', h']

lemma vanishes {S D : Finset G.Edge} (h : S ⊆ E \ D) :
    ∀ x ∈ M.lift D, ∀ e ∈ M.reps S, x e = 0 := by
  rintro _ ⟨z, hz, rfl⟩ e he
  obtain ⟨a, ha, rfl⟩ := mem_image.mp he
  obtain ⟨ha, hc⟩ := mem_filter.mp ha
  exact (hc z).symm.trans ((show (M.φ z).val ∈ space G D from hz).2 a (mem_sdiff.mp (h ha)).2)

def marks (W : Finset G.Edge) := (W.image M.p).image J.src

lemma marks_card (W : Finset G.Edge) : (M.marks W).card ≤ W.card :=
  card_image_le.trans card_image_le

private lemma one_of_bit (v : F₂) (h : v ≠ 0) : v = 1 := by
  fin_cases v
  · exact (h rfl).elim
  · rfl

/-- The projection of an unmarked circuit would be a proper even subset of the cycle. -/
lemma obstruct {W : Finset G.Edge} {P : Finset J.Vertex} {L : ℕ} {A : Finset (Finset J.Edge)}
    (ha : Packing J P L A) (hp : M.marks W ⊆ P) (x : J.CycleSpace)
    (hitx : hit J A x.val) : ¬ useful G W (M.φ x).val := by
  classical
  obtain ⟨C, hc, hall⟩ := hitx
  obtain ⟨⟨⟨a, ha'⟩, hC, _⟩, _, hd⟩ := ha.1 C hc
  let z : J.CycleSpace := ⟨fun e => if e ∈ C then 1 else 0, hC⟩
  let u := (M.φ z).val
  have hu : u ≠ 0 := by
    intro h
    have hz := M.φ.injective ((show M.φ z = 0 from Subtype.ext h).trans (map_zero M.φ).symm)
    have := congrArg (fun f : J.CycleSpace => f.val a) hz
    simp [z, ha'] at this
  let B := G.edgeSupport u
  rintro ⟨c, ⟨w, hw, hw'⟩, hmatch⟩
  have hbit {e} (he : e ∈ B) : e ∉ W ∧ c.val e = u e := by
    have hn : u e ≠ 0 := (mem_filter.mp he).2
    have he' : e ∈ E := by by_contra h; exact hn ((M.φ z).property.2 e h)
    rcases M.coord e he' with h | h
    · have heC : M.p e ∈ C := by by_contra h'; exact hn ((h z).trans (if_neg h'))
      have hnW : e ∉ W := fun heW => disjoint_left.mp hd
        (mem_union_left _ (mem_image_of_mem _ heC))
        (hp (mem_image_of_mem _ (mem_image_of_mem _ heW)))
      refine ⟨hnW, ?_⟩
      rw [hmatch _ hnW, h]
      exact (one_of_bit _ (hall _ heC)).trans (one_of_bit _ hn).symm
    · exact (hn (h z)).elim
  obtain ⟨e, he⟩ := Function.ne_iff.mp hu
  have heB : e ∈ B := mem_filter.mpr ⟨mem_univ _, he⟩
  apply G.restrictCycle_boundary_ne_zero c B ⟨e, heB, by rw [(hbit heB).2]; exact he⟩
    ⟨w, fun h => (hbit h).1 hw, hw'⟩
  have heq : G.extendWord B (G.restrictWord B c.val) = u := by
    funext e
    by_cases h : e ∈ B
    · simpa [PhysicalGraph.extendWord, PhysicalGraph.restrictWord, h] using (hbit h).2
    · have h0 : u e = 0 := by by_contra hn; exact h (mem_filter.mpr ⟨mem_univ _, hn⟩)
      simp [PhysicalGraph.extendWord, h, h0]
  change G.boundary (G.extendWord B (G.restrictWord B c.val)) = 0
  rw [heq]
  exact (M.φ z).property.1

end Model
end Transport

end Erdos1016.Direct
