module

public import Erdos1016.Pancyclic.Supporting.Graph.PancyclicRank
public import Erdos1016.Pancyclic.Supporting.Extremal.Statement

@[expose] public section

set_option autoImplicit false

/-!
# Finite SimpleGraph to physical-edge bridge

This module gives every community-standard graph on `Fin n` an edge-labelled
`PhysicalGraph` with the same underlying simple graph. It also proves the exact
connected Euler rank formula needed to compare the two edge-excess conventions.
The separate translation from a Mathlib cycle walk to a nonzero kernel word is
not part of this adapter yet.
-/

noncomputable section
namespace Erdos1016.Problem1016

open Erdos1016

local instance simpleGraphEdgeFintype {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fintype G.edgeSet := Fintype.ofFinite _

def edgeIndexEquiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fin (Fintype.card G.edgeSet) ≃ G.edgeSet :=
  (Fintype.equivFin G.edgeSet).symm

/-- Enumerate the unordered edges of a finite simple graph as physical labels.
The endpoint order comes from `Sym2.out`; neither loops nor repeated physical
edges are introduced. -/
def physicalOfSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) : PhysicalGraph where
  vertexCount := n
  edgeCount := Fintype.card G.edgeSet
  src e := (edgeIndexEquiv G e).val.out.1
  dst e := (edgeIndexEquiv G e).val.out.2
  noLoops e := by
    intro h
    apply G.not_isDiag_of_mem_edgeSet (edgeIndexEquiv G e).property
    rw [← Sym2.mk_fst_out_snd_out (edgeIndexEquiv G e).val]
    exact Sym2.mk_isDiag_iff.mpr h
  simple e f h := by
    apply (edgeIndexEquiv G).injective
    apply Subtype.ext
    rw [← Sym2.mk_fst_out_snd_out (edgeIndexEquiv G e).val,
        ← Sym2.mk_fst_out_snd_out (edgeIndexEquiv G f).val]
    exact Sym2.eq_iff.mpr h

@[simp] theorem physicalOfSimpleGraph_vertexCount {n : ℕ}
    (G : SimpleGraph (Fin n)) : (physicalOfSimpleGraph G).vertexCount = n := rfl

@[simp] theorem physicalOfSimpleGraph_edgeCount {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (physicalOfSimpleGraph G).edgeCount = Fintype.card G.edgeSet := rfl

theorem physicalOfSimpleGraph_toSimpleGraph {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (physicalOfSimpleGraph G).toSimpleGraph = G := by
  ext (u v : Fin n)
  have hedges (e : (physicalOfSimpleGraph G).Edge) :
      s((physicalOfSimpleGraph G).src e, (physicalOfSimpleGraph G).dst e) =
        (edgeIndexEquiv G e).val :=
    Sym2.mk_fst_out_snd_out _
  constructor
  · rintro ⟨e, _, h⟩
    apply G.mem_edgeSet.mp
    erw [← Sym2.eq_iff.mpr h, hedges e]
    exact (edgeIndexEquiv G e).property
  · intro huv
    let a : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    refine ⟨(edgeIndexEquiv G).symm a, one_ne_zero, Sym2.eq_iff.mp ?_⟩
    exact (hedges _).trans (congrArg Subtype.val ((edgeIndexEquiv G).apply_symm_apply a))

theorem physicalOfSimpleGraph_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) : (physicalOfSimpleGraph G).IsConnected := by
  change (physicalOfSimpleGraph G).toSimpleGraph.Connected
  rw [physicalOfSimpleGraph_toSimpleGraph]
  exact hG

/-- Connected cycle rank is precisely the community edge excess plus one. -/
theorem physicalOfSimpleGraph_rank_eq_excess_add_one {n : ℕ}
    (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hn : 3 ≤ n) (hPan : IsPancyclic G) :
    (physicalOfSimpleGraph G).cycleRank = excess n G + 1 := by
  have hEuler := Extremal.connected_rank_euler (physicalOfSimpleGraph G)
    (physicalOfSimpleGraph_connected G hG)
  have hcycle : HasCycleLength G n := by
    apply hPan n
    · exact hn
    · simp
  obtain ⟨v, p, hp, hlen⟩ := hcycle
  have hnEdges : n ≤ Fintype.card G.edgeSet := by
    have h := hp.isTrail.length_le_card_edgeFinset
    simpa only [hlen, SimpleGraph.edgeFinset_card] using h
  have hEuler' : (physicalOfSimpleGraph G).cycleRank + n =
      Fintype.card G.edgeSet + 1 := by
    simpa [physicalOfSimpleGraph] using hEuler
  unfold excess
  change (physicalOfSimpleGraph G).cycleRank = Fintype.card G.edgeSet - n + 1
  omega

end Erdos1016.Problem1016
