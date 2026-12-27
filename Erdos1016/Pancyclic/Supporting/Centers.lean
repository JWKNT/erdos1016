module

public import Erdos1016.Pancyclic.Supporting.Circuits
public import Erdos1016.Pancyclic.Supporting.Linear.Pushforward
public import Erdos1016.Pancyclic.Supporting.Graph.PackingCover

@[expose] public section

/-! # Realizing prescribed coordinates on a small vertex set -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

section Radius

variable (J : FiniteMultiGraph) (B : Finset J.Edge)

def weight (x : J.EdgeWord) := Finset.univ.filter fun e => x e ≠ 0

def offGraph := J.selectedGraph (fun e => if e ∈ B then 0 else 1)

def Near (r : ℕ) (u v : J.Vertex) : Prop :=
  ∃ p : (offGraph J B).Walk u v, p.length ≤ r

def cloud (r : ℕ) (u : J.Vertex) : Finset J.Vertex := by
  classical
  exact Finset.univ.filter (Near J B r u)

theorem Near.refl (u : J.Vertex) (r : ℕ) : Near J B r u u :=
  ⟨.nil, Nat.zero_le _⟩

theorem Near.edge {e : J.Edge} (he : e ∉ B) : Near J B 1 (J.src e) (J.dst e) := by
  by_cases h : J.src e = J.dst e
  · rw [h]; exact Near.refl _ _ _ _
  exact ⟨.cons ⟨h, e, by simp [he], Or.inl ⟨rfl, rfl⟩⟩ .nil, le_rfl⟩

theorem weight_add (x y : J.EdgeWord) : weight J (x+y) ⊆ weight J x ∪ weight J y := by
  intro e he
  simp [weight] at he ⊢
  by_cases h : x e = 0
  · right; simpa [h] using he
  exact Or.inl h

@[simp] theorem weight_single (e : J.Edge) : weight J (Pi.single e 1) = {e} := by
  ext f
  by_cases h : f = e <;> simp [weight, Pi.single_apply, h]

variable {J B} {r s : ℕ} {u v w : J.Vertex}

@[simp] theorem mem_cloud : v ∈ cloud J B r u ↔ Near J B r u v := by simp [cloud]

theorem Near.symm (h : Near J B r u v) : Near J B r v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

theorem Near.trans (h : Near J B r u v) (h' : Near J B s v w) :
    Near J B (r+s) u w := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩

theorem Near.mono (h : Near J B r u v) (hle : r ≤ s) : Near J B s u v :=
  h.imp fun _ hp => hp.trans hle

private theorem route_aux (p : (offGraph J B).Walk u v) :
    ∃ x : J.EdgeWord, J.boundary x = J.vertexUnit u + J.vertexUnit v ∧
      (∀ e ∈ B, x e = 0) ∧ (weight J x).card ≤ p.length ∧
      ∀ e ∈ weight J x, Near J B p.length u (J.src e) ∧ Near J B p.length u (J.dst e) := by
  induction p with
  | nil =>
    refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp [weight, J.vertexUnit_add_self]
  | @cons a b c h p ih =>
    obtain ⟨x, hx, hxB, hlen, hs⟩ := ih
    have hab : Near J B 1 a b := ⟨.cons h .nil, le_rfl⟩
    obtain ⟨e, he, heq⟩ := h.2
    have heB : e ∉ B := by intro hm; exact he (if_pos hm)
    have hunit : J.boundary (Pi.single e 1) = J.vertexUnit a + J.vertexUnit b := by
      rw [J.boundary_singleEdge]
      rcases heq with hh | hh <;> rw [hh.1, hh.2]
      exact add_comm _ _
    have hsub := weight_add J (Pi.single e 1) x
    rw [weight_single, ← Finset.insert_eq] at hsub
    refine ⟨Pi.single e 1 + x, ?_, ?_, ?_, ?_⟩
    · rw [map_add, hunit, hx, add_assoc, ← add_assoc (J.vertexUnit b),
        J.vertexUnit_add_self, zero_add]
    · intro f hf
      have hfe : f ≠ e := by rintro rfl; exact heB hf
      simp [hxB f hf, Pi.single_apply, hfe]
    · simp only [SimpleGraph.Walk.length_cons]
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hlen))
    · intro f hf
      rcases Finset.mem_insert.mp (hsub hf) with rfl | hm
      · have h1 : Near J B p.length.succ a a := Near.refl _ _ _ _
        have h2 := hab.mono (Nat.succ_le_succ (Nat.zero_le p.length))
        rcases heq with h | h <;> rw [h.1, h.2] <;> exact ⟨by assumption, by assumption⟩
      · have link {v} (hv : Near J B p.length b v) : Near J B (p.length+1) a v :=
          (hab.trans hv).mono (by omega)
        exact ⟨link (hs f hm).1, link (hs f hm).2⟩

theorem Near.route (h : Near J B r u v) :
    ∃ x : J.EdgeWord, J.boundary x = J.vertexUnit u + J.vertexUnit v ∧
      (∀ e ∈ B, x e = 0) ∧ (weight J x).card ≤ r := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨x,hx,hB,hw,-⟩ := route_aux p
  exact ⟨x,hx,hB,hw.trans hp⟩

theorem cloud_path (J : FiniteMultiGraph) (B : Finset J.Edge) {u v : J.Vertex} {r : ℕ}
    (h : v ∈ cloud J B r u) :
    ∃ x : J.EdgeWord, J.boundary x = J.vertexUnit u + J.vertexUnit v ∧
      (weight J x).card ≤ r ∧ verts J (weight J x) ⊆ cloud J B r u := by
  obtain ⟨p,hp⟩ := mem_cloud.mp h
  obtain ⟨x,hx,-,hw,hs⟩ := route_aux p
  refine ⟨x,hx,hw.trans hp,?_⟩
  intro w hw
  apply mem_cloud.mpr
  rcases Finset.mem_union.mp hw with h | h <;> obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
  · exact (hs e he).1.mono hp
  · exact (hs e he).2.mono hp

end Radius

section BallGrowth
open Finset Submodule Module

variable (J : FiniteMultiGraph) (B : Finset J.Edge) (u : J.Vertex)

private theorem cloud_mono {s t : ℕ} (h : s ≤ t) :
    cloud J B s u ⊆ cloud J B t u :=
  fun _ hv => mem_cloud.mpr ((mem_cloud.mp hv).mono h)

/-- Inside a small ball each edge is the sum of two paths from its center.
Otherwise those paths and the edge give a short nonzero even word. -/
private theorem internal_bound (R L : ℕ) (hRL : 2 * R + 1 ≤ L)
    (r : ℕ) (hr : r ≤ R)
    (hshort : ∀ x : J.EdgeWord, J.boundary x = 0 → (weight J x).card ≤ L →
      verts J (weight J x) ⊆ cloud J B R u → x = 0) :
    (J.internalEdges (cloud J B r u)).card ≤ (cloud J B r u).card := by
  classical
  let A := cloud J B r u
  choose p hp hs hv using fun v : ↥A => cloud_path J B v.property
  let E := J.internalEdges A
  let q : ↥E → J.EdgeWord := fun e => Pi.single e.val 1
  have hi : LinearIndependent F₂ q :=
    (Pi.linearIndependent_single_one J.Edge F₂).comp (fun e : ↥E => e.val) Subtype.val_injective
  have hle : span F₂ (Set.range q) ≤ span F₂ (Set.range p) := by
    apply span_le.mpr
    rintro _ ⟨e, rfl⟩
    have he : J.src e.val ∈ A ∧ J.dst e.val ∈ A := (mem_filter.mp e.property).2
    let v : ↥A := ⟨_, he.1⟩
    let w : ↥A := ⟨_, he.2⟩
    let z := p v + p w - q e
    have hz : weight J z ⊆ insert e.val (weight J (p v) ∪ weight J (p w)) := by
      intro f hf
      by_cases h : f = e.val
      · exact mem_insert.mpr (Or.inl h)
      have h0 : z f ≠ 0 := (mem_filter.mp hf).2
      have ha : (p v + p w) f ≠ 0 := by simpa [z, q, Pi.single_apply, h] using h0
      exact mem_insert.mpr (Or.inr (weight_add J _ _ (mem_filter.mpr ⟨mem_univ _, ha⟩)))
    have hsum : p v + p w = q e := by
      apply sub_eq_zero.mp
      apply hshort z
      · rw [show z = p v + p w - Pi.single e.val 1 from rfl,
          map_sub, map_add, hp v, hp w, J.boundary_singleEdge,
          add_add_add_comm, J.vertexUnit_add_self, zero_add]
        exact sub_self _
      · have h := (card_le_card hz).trans (card_insert_le _ _)
        have h' := card_union_le (weight J (p v)) (weight J (p w))
        have hsv := hs v
        have hsw := hs w
        omega
      · apply Finset.Subset.trans _ (cloud_mono J B u hr)
        apply Finset.Subset.trans (union_subset_union (image_subset_image (f := J.src) hz)
          (image_subset_image (f := J.dst) hz))
        have h1 := hv v
        have h2 := hv w
        simp only [verts, image_insert, image_union, union_subset_iff, insert_subset_iff] at h1 h2 ⊢
        exact ⟨⟨he.1, h1.1, h2.1⟩, he.2, h1.2, h2.2⟩
    rw [← hsum]
    exact add_mem (subset_span (Set.mem_range_self v)) (subset_span (Set.mem_range_self w))
  have hh := (Submodule.finrank_mono hle).trans (finrank_range_le_card p)
  simpa only [finrank_span_eq_card hi, Fintype.card_coe] using hh

/-- An edge leaving a ball becomes internal at the next radius. -/
theorem ball_edge_count (r : ℕ) (hb : Disjoint (cloud J B r u) (verts J B)) :
    (J.internalEdges (cloud J B r u)).card + (J.cutEdges (cloud J B r u)).card ≤
      (J.internalEdges (cloud J B (r+1) u)).card := by
  let A := cloud J B r u
  let A' := cloud J B (r+1) u
  have hm : A ⊆ A' := cloud_mono J B u (Nat.le_succ _)
  have sub : J.internalEdges A ∪ J.cutEdges A ⊆ J.internalEdges A' := by
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp he with hi | he'
    · obtain ⟨_, h1, h2⟩ := mem_filter.mp hi
      exact ⟨hm h1, hm h2⟩
    rcases (mem_filter.mp he').2 with ⟨h1,_⟩ | ⟨_,h2⟩
    · have h : e ∉ B := fun h => disjoint_left.mp hb h1
        (mem_union.mpr (Or.inl (mem_image_of_mem J.src h)))
      exact ⟨hm h1, mem_cloud.mpr ((mem_cloud.mp h1).trans (Near.edge J B h))⟩
    · have h : e ∉ B := fun h => disjoint_left.mp hb h2
        (mem_union.mpr (Or.inr (mem_image_of_mem J.dst h)))
      exact ⟨mem_cloud.mpr ((mem_cloud.mp h2).trans (Near.edge J B h).symm), hm h2⟩
  have hd : Disjoint (J.internalEdges A) (J.cutEdges A) := by
    apply disjoint_left.mpr
    intro e hi he
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp he).2
    tauto
  rw [← card_union_of_disjoint hd]
  exact card_le_card sub

theorem ballGrowth_of_girth (R L : ℕ) (hRL : 2 * R + 1 ≤ L)
    (r : ℕ) (hr : r < R)
    (hc : ∀ v ∈ cloud J B r u, J.degree v = 3)
    (hb : Disjoint (cloud J B R u) (verts J B))
    (hshort : ∀ x : J.EdgeWord, J.boundary x = 0 → (weight J x).card ≤ L →
      verts J (weight J x) ⊆ cloud J B R u → x = 0) :
    2 * (cloud J B r u).card ≤ (cloud J B (r+1) u).card := by
  have hh := (ball_edge_count J B u r (hb.mono_left (cloud_mono J B u hr.le))).trans
    (internal_bound J B u R L hRL (r+1) hr hshort)
  have sum := J.sum_region_degree (cloud J B r u)
  rw [sum_congr rfl hc, sum_const, smul_eq_mul] at sum
  have := internal_bound J B u R L hRL r hr.le hshort
  omega

theorem ballGrowth (r : ℕ) (hr : r < 16)
    (hc : ∀ v ∈ cloud J B r u, J.degree v = 3)
    (hb : Disjoint (cloud J B 16 u) (verts J B))
    (hshort : ∀ x : J.EdgeWord, J.boundary x = 0 → (weight J x).card ≤ 40 →
      verts J (weight J x) ⊆ cloud J B 16 u → x = 0) :
    2 * (cloud J B r u).card ≤ (cloud J B (r+1) u).card :=
  ballGrowth_of_girth J B u 16 40 (by decide) r hr hc hb hshort

end BallGrowth

section SpanRoute
open BoundaryTrace Finset

private theorem expand_boundary (J : FiniteMultiGraph) (z : J.EdgeWord) :
    J.boundary z = ∑ e, z e • (J.vertexUnit (J.src e) + J.vertexUnit (J.dst e)) := by
  have h : (∑ e, z e • (Pi.single e 1 : J.EdgeWord)) = z := by
    funext e
    simp [sum_apply, Pi.single_apply]
  simpa only [map_sum, map_smul, J.boundary_singleEdge] using (congrArg J.boundary h).symm

/-- A basis of demands on the centers uses at most one short route per center. -/
theorem spanRoute (J : FiniteMultiGraph) (B : Finset J.Edge) (C : Finset J.Vertex)
    (hb : verts J B ⊆ C) (hc : ∀ u, ∃ v ∈ C, Near J B 32 u v)
    (x : J.EdgeWord) (hx : x ∈ J.CycleSpace) :
    ∃ (y : J.EdgeWord) (D : Finset J.Vertex), y ∈ J.CycleSpace ∧
      (∀ e ∈ B, y e = x e) ∧ C ⊆ D ∧ (∀ e, y e ≠ 0 → J.src e ∈ D) ∧
      D.card ≤ 67 * C.card := by
  classical
  have hcn (u : J.Vertex) : ∃ v : C, Near J B 32 u v.val ∧ (u ∈ C → v.val = u) := by
    by_cases h : u ∈ C
    · exact ⟨⟨u,h⟩, Near.refl J B u 32, fun _ => rfl⟩
    obtain ⟨v,hv,hu⟩ := hc u
    exact ⟨⟨v,hv⟩, hu, fun h' => (h h').elim⟩
  choose c hnear hfix using hcn
  have hu (u : J.Vertex) : J.vertexUnit u = unitWord u := by
    funext w
    simp [FiniteMultiGraph.vertexUnit, Pi.single_apply, eq_comm]
  let p := push (Subtype.val : ↥C → J.Vertex)
  let b (e : J.Edge) := unitWord (c (J.src e)) + unitWord (c (J.dst e))
  let v (e : J.Edge) := if e ∈ B then 0 else b e
  have hp (e : J.Edge) : p (b e) =
      J.vertexUnit (c (J.src e)).val + J.vertexUnit (c (J.dst e)).val := by
    simp only [p, b, map_add, push_unit, hu]
  let x₀ := J.restrictEdges B x
  let t := ∑ e, x e • v e
  have htotal : J.boundary x₀ + p t = 0 := by
    have h := congrArg (push c) (show J.boundary x = 0 from hx)
    rw [expand_boundary] at h
    simp_rw [hu] at h
    simp only [map_sum, map_add, map_smul, push_unit, map_zero] at h
    have hz : (∑ e, x e • b e) = 0 := h
    rw [← map_zero p, ← hz, expand_boundary]
    simp only [t, map_sum, map_smul, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ B
    · have hs := hfix (J.src e) (hb (mem_union_left _ (mem_image_of_mem J.src he)))
      have hd := hfix (J.dst e) (hb (mem_union_right _ (mem_image_of_mem J.dst he)))
      simp [v, he, hp, hs, hd, x₀, FiniteMultiGraph.restrictEdges]
    · simp [v, he, x₀, FiniteMultiGraph.restrictEdges]
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' F₂ v
  letI : Fintype κ := Fintype.ofInjective a ha
  have hκ : Fintype.card κ ≤ C.card := by simpa using hi.fintype_card_le_finrank
  have ht : t ∈ Submodule.span F₂ (Set.range (v ∘ a)) := by
    rw [hs]
    exact (Submodule.mem_span_range_iff_exists_fun F₂).mpr ⟨x,rfl⟩
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp ht
  have route (e : J.Edge) : ∃ w : J.EdgeWord,
      J.boundary w = p (v e) ∧ (∀ f ∈ B, w f = 0) ∧ (weight J w).card ≤ 65 := by
    by_cases he : e ∈ B
    · exact ⟨0, by simp [v, he], fun _ _ => rfl, by simp [weight]⟩
    rw [show v e = b e from if_neg he, hp]
    exact (((hnear (J.src e)).symm.trans (Near.edge J B he)).trans (hnear (J.dst e))).route
  choose w hw hwB hwc using route
  let z := ∑ i, d i • w (a i)
  let S (i : κ) := (weight J (w (a i))).image J.src
  refine ⟨x₀ + z, C ∪ univ.biUnion S, ?_, ?_, subset_union_left, ?_, ?_⟩
  · have hz : J.boundary z = p t := by
      rw [← hd]
      simp only [z, map_sum, map_smul, hw, Function.comp_apply]
    exact (map_add J.boundary x₀ z).trans (hz.symm ▸ htotal)
  · intro e he
    simp [x₀, FiniteMultiGraph.restrictEdges, he, z, sum_apply, hwB _ e he]
  · intro e h
    by_cases he : e ∈ B
    · exact mem_union_left _ (hb (mem_union_left _ (mem_image_of_mem J.src he)))
    apply Classical.byContradiction
    intro hn
    have hwz (i : κ) : w (a i) e = 0 := by
      by_contra hi'
      exact hn (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ i,
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ e,hi'⟩)⟩))
    exact h (by simp [x₀, FiniteMultiGraph.restrictEdges, he, z, sum_apply, hwz])
  · have hS := card_biUnion_le_card_mul (univ : Finset κ) S 65
      (fun i _ => card_image_le.trans (hwc (a i)))
    rw [card_univ] at hS
    have := card_union_le C (univ.biUnion S)
    omega

end SpanRoute

section Sparse
open Finset

variable (J : FiniteMultiGraph) (B : Finset J.Edge)

private theorem vertices_le (C : Finset J.Edge) : (verts J C).card ≤ 2 * C.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

/-- Every short nonempty even set meets a marked vertex or a cycle of this packing. -/
private theorem barrier (P : Finset J.Vertex) :
    ∃ A, Packing J P 40 A ∧ ∀ x : J.EdgeWord, J.boundary x = 0 →
      (weight J x).card ≤ 40 →
      Disjoint (verts J (weight J x)) (P ∪ A.biUnion (verts J)) → x = 0 := by
  classical
  let S := univ.filter fun C => circuit J C ∧ C.card ≤ 40 ∧ Disjoint (verts J C) P
  have hne (C) (hC : C ∈ S) : (verts J C).Nonempty := by
    obtain ⟨e,he⟩ := (mem_filter.mp hC).2.1.1
    exact ⟨_, mem_union_left _ (mem_image_of_mem J.src he)⟩
  obtain ⟨A, hA, hd, hh⟩ := PackingCover.exists_maximal_disjoint_family S (verts J) hne
  refine ⟨A, ⟨fun _ h => (mem_filter.mp (hA h)).2, fun {_} h {_} h' => hd _ h _ h'⟩,
    fun x hx hw h => ?_⟩
  by_contra hne
  obtain ⟨C,hC,hxC⟩ := shortCircuit J x hx hne
  have hsub : verts J C ⊆ verts J (weight J x) :=
    union_subset_union (image_mono J.src hxC) (image_mono J.dst hxC)
  have hmem : C ∈ S := mem_filter.mpr ⟨mem_univ _,hC,(card_le_card hxC).trans hw,
    h.mono hsub subset_union_left⟩
  obtain ⟨v,hv⟩ := hh C hmem
  obtain ⟨hA,hC⟩ := mem_inter.mp hv
  exact disjoint_left.mp h (hsub hC) (mem_union_right _ hA)

/-- A maximal packing of the remaining radius-16 balls gives a radius-32 cover. -/
private theorem cover (R : Finset J.Vertex) (hB : verts J B ⊆ R)
    (hc : ∀ v, v ∉ R → J.degree v = 3)
    (hs : ∀ x : J.EdgeWord, J.boundary x = 0 → (weight J x).card ≤ 40 →
      Disjoint (verts J (weight J x)) R → x = 0) :
    ∃ F : Finset J.Vertex, 65536 * F.card ≤ J.vertexCount ∧
      ∀ u, ∃ v ∈ R ∪ F, Near J B 32 u v := by
  classical
  let S := univ.filter fun u => Disjoint (cloud J B 16 u) R
  have hn (u : J.Vertex) : u ∈ cloud J B 16 u := mem_cloud.mpr (Near.refl _ _ _ _)
  obtain ⟨F,hF,hd,hh⟩ := PackingCover.exists_maximal_disjoint_family S (cloud J B 16)
    (fun u _ => ⟨u,hn u⟩)
  refine ⟨F, ?_, fun u => ?_⟩
  · have growth (u) (hu : u ∈ F) (r : ℕ) (hr : r ≤ 16) :
        2 ^ r ≤ (cloud J B r u).card := by
      have hd := (mem_filter.mp (hF hu)).2
      induction r with
      | zero => exact card_pos.mpr ⟨_,mem_cloud.mpr (Near.refl _ _ _ _)⟩
      | succ r ih =>
        rw [pow_succ']
        refine (Nat.mul_le_mul_left _ (ih (by omega))).trans
          (ballGrowth J B u r hr ?_ (hd.mono_right hB) ?_)
        · intro v hv
          exact hc v (disjoint_left.mp hd
            (mem_cloud.mpr ((mem_cloud.mp hv).mono (by omega))))
        · exact fun x hx hw h => hs x hx hw (hd.mono_left h)
    have hdisj : (F : Set J.Vertex).PairwiseDisjoint (cloud J B 16) :=
      fun {_} h {_} h' => hd _ h _ h'
    calc
      _ = ∑ _u ∈ F, 2 ^ (16 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ u ∈ F, (cloud J B 16 u).card := sum_le_sum fun u hu => growth u hu 16 le_rfl
      _ = (F.biUnion (cloud J B 16)).card := (card_biUnion hdisj).symm
      _ ≤ J.vertexCount := by simpa using card_le_univ (F.biUnion (cloud J B 16))
  · by_cases h : Disjoint (cloud J B 16 u) R
    · obtain ⟨w,hw⟩ := hh u (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨h1,h2⟩ := mem_inter.mp hw
      obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp h1
      exact ⟨v,mem_union_right _ hv,(mem_cloud.mp h2).trans (mem_cloud.mp hv').symm⟩
    obtain ⟨v,hv,hr⟩ := not_disjoint_iff.mp h
    exact ⟨v,mem_union_left _ hr,(mem_cloud.mp hv).mono (by decide)⟩

set_option exponentiation.threshold 1024 in
private theorem small_cost {k p : ℕ} (hk : 2 ^ 1024 ≤ k) (hp : p ^ 2 ≤ 4*k) :
    100000000 * p ≤ k := by
  have hk' : 40000000000000000 ≤ k :=
    (show 40000000000000000 ≤ 2 ^ 56 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (show 56 ≤ 1024 by decide)).trans hk)
  by_cases h : 400000000 ≤ p
  · rw [sq] at hp
    have := Nat.mul_le_mul_right p h
    omega
  omega

theorem sparse (J : FiniteMultiGraph) (k : ℕ) (hk : 2 ^ 1024 ≤ k)
    (hv : J.vertexCount ≤ 2*k+2) (P : Finset J.Vertex) (hp : P.card ^ 2 ≤ 4*k)
    (hc : ∀ v, v ∉ P → J.degree v = 3)
    (hs : ∀ A, Packing J P 40 A → A.card ^ 2 < k)
    (B : Finset J.Edge) (hb : 8192 * B.card ≤ k) (x : J.EdgeWord) (hx : x ∈ J.CycleSpace) :
    ∃ (y : J.EdgeWord) (D : Finset J.Vertex), y ∈ J.CycleSpace ∧
      (∀ e ∈ B, y e = x e) ∧ P ⊆ D ∧ verts J B ⊆ D ∧
      (∀ e, y e ≠ 0 → J.src e ∈ D) ∧ 1000 * D.card ≤ 19*k := by
  obtain ⟨A,hA,hh⟩ := barrier J P
  let R := P ∪ A.biUnion (verts J) ∪ verts J B
  have hpR : P ⊆ R := Subset.trans subset_union_left subset_union_left
  obtain ⟨F,hF,hcover⟩ := cover J B R subset_union_right
    (fun v h => hc v (fun hv => h (hpR hv)))
    (fun z hz hw h => hh z hz hw (h.mono_right subset_union_left))
  have hB : verts J B ⊆ R ∪ F := Subset.trans subset_union_right subset_union_left
  obtain ⟨y,D,hy,he,hsub,hsup,hd⟩ := spanRoute J B (R ∪ F) hB hcover x hx
  refine ⟨y,D,hy,he,Subset.trans hpR (Subset.trans subset_union_left hsub),
    Subset.trans hB hsub,hsup,?_⟩
  have hcA := card_biUnion_le_card_mul A (verts J) 80
    (fun C hC => (vertices_le J C).trans (Nat.mul_le_mul_left 2 (hA.1 C hC).2.1))
  have hsA := hs A hA
  have hp' := small_cost hk hp
  have ha' := small_cost (p := A.card) hk (by omega)
  have hvB := vertices_le J B
  have hr := card_union_le P (A.biUnion (verts J))
  have hr' : R.card ≤ (P ∪ A.biUnion (verts J)).card + (verts J B).card := card_union_le _ _
  have hf' := card_union_le R F
  omega

end Sparse

end Erdos1016.Direct
