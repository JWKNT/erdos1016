module

public import Erdos1016.Pancyclic.Supporting.ExactMaximum.Cycles

@[expose] public section

/-! # Disjoint circuits and the active edge set -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

section Packing

variable (J : FiniteMultiGraph)
def verts (C : Finset J.Edge) := C.image J.src ∪ C.image J.dst
def circuit (C : Finset J.Edge) : Prop :=
  C.Nonempty ∧ J.boundary (fun e => if e ∈ C then 1 else 0) = 0 ∧
  (J.selectedGraph (fun e => if e ∈ C then 1 else 0) |>.induce
    (↑(verts J C) : Set J.Vertex)).Connected

def Packing (P : Finset J.Vertex) (L : ℕ) (A : Finset (Finset J.Edge)) : Prop :=
  (∀ C ∈ A, circuit J C ∧ C.card ≤ L ∧ Disjoint (verts J C) P) ∧
  (A : Set (Finset J.Edge)).Pairwise (fun C D => Disjoint (verts J C) (verts J D))

def hit (A : Finset (Finset J.Edge)) (x : J.EdgeWord) : Prop :=
  ∃ C ∈ A, ∀ e ∈ C, x e ≠ 0

def options (U : Submodule F₂ J.EdgeWord) (C : Finset J.Edge) : ℕ :=
  Nat.card (Set.range fun z : U => fun e : ↥C => z.val e.val)

def active (U : Submodule F₂ J.EdgeWord) : Finset J.Edge := by
  classical
  exact Finset.univ.filter fun e => ∃ z ∈ U, z e ≠ 0

def ends (U : Submodule F₂ J.EdgeWord) (v : J.Vertex) : ℕ :=
  J.selectedDegree (fun e => if e ∈ active J U then 1 else 0) v

end Packing

section ShortCircuit
open Finset

/-- A minimal nonempty even support is connected on its endpoints. -/
theorem shortCircuit (J : FiniteMultiGraph) (x : J.EdgeWord)
    (hx : J.boundary x = 0) (hn : x ≠ 0) :
    ∃ C : Finset J.Edge, circuit J C ∧ C ⊆ univ.filter (fun e => x e ≠ 0) := by
  classical
  let S := univ.filter fun e => x e ≠ 0
  let f (C : Finset J.Edge) : J.EdgeWord := fun e => if e ∈ C then 1 else 0
  let P (C : Finset J.Edge) := C.Nonempty ∧ J.boundary (f C) = 0
  have hs : P S := by
    have he : f S = x := by
      funext e
      have hb : x e = 0 ∨ x e = 1 := by
        generalize x e = a
        fin_cases a <;> first | left; rfl | right; rfl
      rcases hb with h | h <;> simp [f, S, h]
    obtain ⟨e, h⟩ := Function.ne_iff.mp hn
    exact ⟨⟨e, mem_filter.mpr ⟨mem_univ _, h⟩⟩, he.symm ▸ hx⟩
  obtain ⟨C, hsub, hmin⟩ := {C | P C}.toFinite.exists_le_minimal hs
  have hC : P C := hmin.prop
  refine ⟨C, ⟨hC.1, hC.2, ?_⟩, hsub⟩
  obtain ⟨a, ha⟩ := hC.1
  let V : Set J.Vertex := ↑(verts J C)
  let H := (J.selectedGraph (f C)).induce V
  have src {e} (he : e ∈ C) : J.src e ∈ V := mem_union_left _ (mem_image_of_mem _ he)
  have dst {e} (he : e ∈ C) : J.dst e ∈ V := mem_union_right _ (mem_image_of_mem _ he)
  let u : V := ⟨J.src a, src ha⟩
  let R (v : J.Vertex) := ∃ hv : v ∈ V, H.Reachable u ⟨v, hv⟩
  have same (e) (he : e ∈ C) : R (J.src e) ↔ R (J.dst e) := by
    by_cases h : J.src e = J.dst e
    · rw [h]
    have adj : H.Adj ⟨J.src e, src he⟩ ⟨J.dst e, dst he⟩ :=
      ⟨h, e, by simp [f, he], Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨fun ⟨_, p⟩ => ⟨_, p.trans adj.reachable⟩,
      fun ⟨_, p⟩ => ⟨_, p.trans adj.symm.reachable⟩⟩
  let D := C.filter fun e => R (J.src e)
  have hD : P D := by
    refine ⟨⟨a, mem_filter.mpr ⟨ha, src ha, SimpleGraph.Reachable.refl u⟩⟩, ?_⟩
    funext v
    have h : J.boundary (f D) v = J.boundary (if R v then f C else 0) v := by
      change (∑ e, ((if J.src e = v then f D e else 0) +
        (if J.dst e = v then f D e else 0))) = ∑ e,
        ((if J.src e = v then (if R v then f C else 0) e else 0) +
        (if J.dst e = v then (if R v then f C else 0) e else 0))
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ C
      · by_cases hs : J.src e = v
        · by_cases hv : R v <;> simp [f, D, he, hs, hv]
        by_cases hd : J.dst e = v
        · by_cases hv : R v <;> simp [f, D, he, hs, same e he, hd, hv]
        simp [hs, hd]
      by_cases hv : R v <;> simp [f, D, he, hv]
    split_ifs at h <;> simpa [hC.2] using h
  have all : C ⊆ D := hmin.2 hD (filter_subset _ _)
  have rs (e) (he : e ∈ C) : R (J.src e) := (mem_filter.mp (all he)).2
  refine (SimpleGraph.connected_iff_exists_forall_reachable H).mpr ⟨u, ?_⟩
  rintro ⟨v, hv⟩
  have hr : R v := by
    rcases mem_union.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := mem_image.mp h
    · exact rs _ he
    · exact (same e he).mp (rs _ he)
  exact hr.choose_spec

end ShortCircuit

section Many

/-- Repeat the search, excluding all vertices used by earlier circuits. -/
theorem many (J : FiniteMultiGraph) (U : Submodule F₂ J.EdgeWord)
    (k L b N : ℕ) (P : Finset J.Vertex)
    (hu : 10000 * P.card ≤ 191 * k) (hr : 10000 * (2 * L * N) ≤ k) (hk : 0 < k)
    (seek : ∀ D : Finset J.Vertex, P ⊆ D → 50 * D.card < k →
      ∃ C, circuit J C ∧ C.card ≤ L ∧ Disjoint (verts J C) D ∧ options J U C ≤ 2 ^ b) :
    ∃ A, Packing J P L A ∧ A.card = N ∧ ∀ C ∈ A, options J U C ≤ 2 ^ b := by
  classical
  induction N with
  | zero => exact ⟨∅, by simp [Packing]⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hr
    obtain ⟨A, ⟨ha, hp⟩, hA, ho⟩ := ih (by omega)
    let D := P ∪ A.biUnion (verts J)
    have hP : P ⊆ D := Finset.subset_union_left
    have hD (B) (hB : B ∈ A) : verts J B ⊆ D :=
      (Finset.subset_biUnion_of_mem (verts J) hB).trans Finset.subset_union_right
    have hv := Finset.card_biUnion_le_card_mul A (verts J) (2 * L) fun B hB => by
      unfold verts
      apply (Finset.card_union_le _ _).trans
      rw [two_mul]
      exact Nat.add_le_add (Finset.card_image_le.trans (ha B hB).2.1)
        (Finset.card_image_le.trans (ha B hB).2.1)
    rw [hA, Nat.mul_comm n] at hv
    have hd : D.card ≤ P.card + (A.biUnion (verts J)).card := Finset.card_union_le _ _
    obtain ⟨C, hc, hl, hdj, hu'⟩ := seek D hP (by omega)
    have hn : C ∉ A := by
      intro h
      obtain ⟨e, he⟩ := hc.1
      have hm : J.src e ∈ verts J C :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem J.src he)
      exact Finset.disjoint_left.mp hdj hm (hD C h hm)
    refine ⟨insert C A, ⟨?_, ?_⟩, by rw [Finset.card_insert_of_notMem hn, hA], ?_⟩
    · rw [Finset.forall_mem_insert]
      exact ⟨⟨hc, hl, hdj.mono_right hP⟩, ha⟩
    · rw [Finset.coe_insert]
      exact Set.pairwise_insert.mpr ⟨hp, fun B hB _ =>
        ⟨hdj.mono_right (hD B hB), (hdj.mono_right (hD B hB)).symm⟩⟩
    · rw [Finset.forall_mem_insert]
      exact ⟨hu', ho⟩

end Many

section Active
open Finset
variable (J : FiniteMultiGraph) (U : Submodule F₂ J.EdgeWord)

/-- Restrict the boundary map to the active edges and their ends. -/
private theorem active_rank
    (hr : ∀ x ∈ J.CycleSpace, (∀ e, e ∉ active J U → x e = 0) → x ∈ U) :
    (active J U).card ≤ (verts J (active J U)).card + Module.finrank F₂ U := by
  classical
  let A := active J U
  let V := verts J A
  let f : (↥A → F₂) →ₗ[F₂] J.EdgeWord :=
    { toFun := fun x e => if he : e ∈ A then x ⟨e, he⟩ else 0
      map_add' := by intros; funext e; by_cases he : e ∈ A <;> simp [he]
      map_smul' := by intros; funext e; by_cases he : e ∈ A <;> simp [he] }
  let δ : (↥A → F₂) →ₗ[F₂] (↥V → F₂) :=
    (LinearMap.funLeft F₂ F₂ (fun v : ↥V => v.val)).comp (J.boundary.comp f)
  have hmem (x : LinearMap.ker δ) : f x.1 ∈ U := by
    apply hr
    · show J.boundary (f x.1) = 0
      funext v
      by_cases hv : v ∈ V
      · exact congrFun (LinearMap.mem_ker.mp x.2) ⟨v, hv⟩
      · change (∑ e, ((if J.src e = v then f x.1 e else 0) +
                       (if J.dst e = v then f x.1 e else 0))) = 0
        apply sum_eq_zero
        intro e _
        by_cases he : e ∈ A
        · have hs : J.src e ≠ v := fun h => hv (mem_union_left _ (mem_image.mpr ⟨e, he, h⟩))
          have hd : J.dst e ≠ v := fun h => hv (mem_union_right _ (mem_image.mpr ⟨e, he, h⟩))
          simp [hs, hd]
        · simp [f, he]
    · exact fun e he => dif_neg he
  let g := LinearMap.codRestrict U (f.comp (LinearMap.ker δ).subtype) hmem
  have hi : Function.Injective g := by
    intro x y h
    have h' : f x.1 = f y.1 := congrArg Subtype.val h
    apply Subtype.ext
    funext e
    simpa [f] using congrFun h' e.1
  have h := δ.finrank_range_add_finrank_ker
  have hle := Nat.add_le_add (LinearMap.range δ).finrank_le
    (LinearMap.finrank_le_finrank_of_injective hi)
  rw [h] at hle
  simpa [A, V] using hle

private theorem active_min (hu : U ≤ J.CycleSpace) {v : J.Vertex}
    (hv : v ∈ verts J (active J U)) : 2 ≤ ends J U v := by
  classical
  have hex : ∃ e ∈ active J U, J.src e = v ∨ J.dst e = v := by
    rcases mem_union.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := mem_image.mp h
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  obtain ⟨e, he, h⟩ := hex
  obtain ⟨x, hx, hxe⟩ := (mem_filter.mp he).2
  have hp : 0 < J.selectedDegree x v := by
    rcases h with rfl | rfl
    · exact J.selectedDegree_src_pos hxe
    · exact J.selectedDegree_dst_pos hxe
  have heven : 2 ∣ J.selectedDegree x v := by
    apply (ZMod.natCast_eq_zero_iff _ 2).mp
    rw [← J.boundary_apply_eq_selectedDegree]
    exact congrFun (LinearMap.mem_ker.mp (hu hx)) v
  refine le_trans (show 2 ≤ J.selectedDegree x v by omega) ?_
  rw [ends, J.selectedDegree_eq_sum_endpoints, J.selectedDegree_eq_sum_endpoints]
  apply sum_le_sum
  intro a _
  by_cases ha : x a = 0
  · simp [ha]
  · have hm : a ∈ active J U := mem_filter.mpr ⟨mem_univ _, x, hx, ha⟩
    simp [ha, hm]

theorem active_bound (hu : U ≤ J.CycleSpace)
    (hr : ∀ x ∈ J.CycleSpace, (∀ e, e ∉ active J U → x e = 0) → x ∈ U) :
    ∃ D : Finset J.Vertex, D.card ≤ 2 * Module.finrank F₂ U ∧
      ∀ v, v ∉ D → ends J U v ≤ 2 := by
  classical
  let V := verts J (active J U)
  let D := V.filter fun v => 2 < ends J U v
  have hsum : ∑ v, ends J U v = 2 * (active J U).card := by
    simpa [ends] using J.sum_selectedDegree (fun e => if e ∈ active J U then 1 else 0)
  refine ⟨D, ?_, ?_⟩
  · have h : V.card * 2 + D.card ≤ 2 * (active J U).card := by
      rw [← hsum, show V.card * 2 = ∑ _v ∈ V, 2 by simp,
        show D.card = ∑ v ∈ V, if 2 < ends J U v then 1 else 0 by
          rw [← sum_filter]; simp [D], ← sum_add_distrib]
      refine le_trans (sum_le_sum (g := ends J U) ?_)
        (sum_le_sum_of_subset (subset_univ V))
      intro v hv
      have := active_min J U hu hv
      split <;> omega
    have := active_rank J U hr
    unfold V at h
    omega
  · intro v hv
    refine le_of_not_gt fun h => hv (mem_filter.mpr ⟨?_, h⟩)
    unfold ends at h
    obtain ⟨e, he, hs⟩ := J.exists_edge_of_selectedDegree_pos (lt_trans (by decide : 0 < 2) h)
    have hm : e ∈ active J U := by simpa using he
    rcases hs with hs | hs
    · exact mem_union_left _ (mem_image.mpr ⟨e, hm, hs⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, hm, hs⟩)

end Active

end Erdos1016.Direct
