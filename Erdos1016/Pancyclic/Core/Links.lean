module

public import Erdos1016.Pancyclic.Core.Interior
public import Erdos1016.Pancyclic.Supporting.Graph.Multigraph.RegionBoundaryUnion

@[expose] public section

/-! # Cycles with several links lie near one another -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Strong

section LargeComponent
open Finset FiniteMultiGraph FiniteMultiGraph.ExteriorComponents

/-- Intersect the ambient components with H. Any union of these pieces has
its internal boundary in the cut of A. Thus one component contains almost all of H. -/
theorem large_component (G : FiniteMultiGraph) (H A : Finset G.Vertex) (s : ℕ)
    (_hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s) (hh : 50*(384*s) < H.card)
    (hn : NoSplit G H s) (ha : A ⊆ H) (has : A.card ≤ 2*(384*s))
    (hcut : (G.cutEdges A).card ≤ A.card) :
    ∃ c : Component G Aᶜ, (H \ vertices G Aᶜ c).card < 16*(384*s) := by
  classical
  let B (S : Finset (Component G Aᶜ)) := H ∩ S.biUnion (vertices G Aᶜ)
  have sides (S) : (B S).card < 16*(384*s) ∨ (H \ B S).card < 16*(384*s) := by
    refine hn _ inter_subset_left ((card_le_card ?_).trans (hcut.trans has))
    intro e he
    obtain ⟨hb, hi⟩ := mem_inter.mp he
    obtain ⟨hsrc, hdst⟩ := (mem_filter.mp hi).2
    have cross {u v : G.Vertex} (hu : u ∈ B S) (hv : v ∉ B S) (hvH : v ∈ H)
        (h : G.toSimpleGraph.Adj u v) : u ∉ A ∧ v ∈ A := by
      obtain ⟨c, hc, hu'⟩ := mem_biUnion.mp (mem_inter.mp hu).2
      refine ⟨mem_compl.mp (vertices_subset G Aᶜ c hu'), ?_⟩
      by_contra hv'
      exact hv (mem_inter.mpr ⟨hvH, mem_biUnion.mpr
        ⟨c, hc, adjacent_stays G Aᶜ c hu' (mem_compl.mpr hv') h⟩⟩)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases (mem_filter.mp hb).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inr (cross hu hv hdst ⟨fun h => hv (h ▸ hu), e, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inl (cross hv hu hsrc ⟨fun h => hu (h ▸ hv), e, Or.inr ⟨rfl, rfl⟩⟩).symm
  by_contra h
  have small (S : Finset (Component G Aᶜ)) : (B S).card < 16*(384*s) := by
    induction S using Finset.induction_on with
    | empty => simp [B]; omega
    | @insert c S _ ih =>
      have hc := (sides {c}).resolve_right (fun h' => h ⟨c, by simpa [B] using h'⟩)
      apply (sides (insert c S)).resolve_right
      have hp : B (insert c S) = B {c} ∪ B S := by simp [B, inter_union_distrib_left]
      have hsum := (congrArg card hp).le.trans (card_union_le (B {c}) (B S))
      have := card_le_card_sdiff_add_card (s := H) (t := B (insert c S))
      omega
  have cover : H \ A ⊆ B univ := by
    intro v hv
    obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hv
    exact mem_inter.mpr ⟨hvH, mem_biUnion.mpr ⟨_, mem_univ _,
      (mem_vertices G Aᶜ _ v).mpr ⟨mem_compl.mpr hvA, rfl⟩⟩⟩
  have := (card_le_card cover).trans_lt (small univ)
  have := card_sdiff_add_card_eq_card ha
  omega

end LargeComponent

section ComponentDistance
open Direct FiniteMultiGraph ExteriorComponents Finset

/-- Leaving a component of the complement requires visiting a deleted vertex. -/
private theorem exit_near {G : FiniteMultiGraph} {A : Finset G.Vertex}
    (c : Component G Aᶜ) {u x : G.Vertex} (p : (offGraph G ∅).Walk u x)
    (hu : u ∈ vertices G Aᶜ c) (hx : x ∉ vertices G Aᶜ c) :
    ∃ y ∈ A, Near G ∅ p.length y x := by
  induction p with
  | nil => exact (hx hu).elim
  | @cons u v x h p ih =>
    by_cases hv : v ∈ vertices G Aᶜ c
    · obtain ⟨y, hy, hp⟩ := ih hv hx
      exact ⟨y, hy, hp.mono (by simp)⟩
    obtain ⟨e, -, he⟩ := h.2
    exact ⟨v, by
      by_contra hn
      exact hv (adjacent_stays G Aᶜ c hu (mem_compl.mpr hn) ⟨h.1, e, he⟩),
      p, by simp⟩

/-- A first vertex at distance a from A would have a large ball outside c. -/
theorem small_close (G : FiniteMultiGraph) (H A : Finset G.Vertex) (s : ℕ)
    (hg : G.toSimpleGraph.Connected) (hs : 26000 ≤ s) (hdeep : Deep G H A s)
    (hb : BallLower G H s) (c : Component G Aᶜ)
    (hsize : (H \ vertices G Aᶜ c).card < 16 * (384*s)) :
    (vertices G Aᶜ c)ᶜ ⊆ H ∧
    ∀ x ∈ (vertices G Aᶜ c)ᶜ, ∃ y ∈ A, Near G ∅ (s/32-1) y x := by
  obtain ⟨⟨u, hu⟩⟩ := (vertices_connected G Aᶜ c).nonempty
  have hclose {x u} (p : G.toSimpleGraph.Walk x u)
      (hx : x ∉ vertices G Aᶜ c) (hu : u ∈ vertices G Aᶜ c) :
      ∃ y ∈ A, Near G ∅ (s/32-1) y x := by
    induction p with
    | nil => exact (hx hu).elim
    | @cons x v u h p ih =>
      by_cases hv : v ∈ vertices G Aᶜ c
      · exact ⟨x, by
          by_contra hn
          exact hx (adjacent_stays G Aᶜ c hv (mem_compl.mpr hn) h.symm),
          Near.refl _ _ _ _⟩
      obtain ⟨y, hy, hyv⟩ := ih hv hu
      have hvx : Near G ∅ 1 v x := by
        obtain ⟨e, he⟩ := h.symm.2
        exact ⟨.cons ⟨h.symm.1, e, by simp, he⟩ .nil, le_rfl⟩
      have hH : cloud G ∅ (s/32-1) x ⊆ H := by
        intro z hz
        exact hdeep y hy (mem_cloud.mpr
          (((hyv.trans hvx).trans (mem_cloud.mp hz)).mono (by omega)))
      by_contra hn
      apply not_le_of_gt hsize
      refine (hb x hH).trans (card_le_card ?_)
      intro z hz
      refine mem_sdiff.mpr ⟨hH hz, fun hc => hn ?_⟩
      obtain ⟨q, hq⟩ := (mem_cloud.mp hz).symm
      obtain ⟨w, hw, hwx⟩ := exit_near c q hc hx
      exact ⟨w, hw, hwx.mono hq⟩
  have hall (x) (hx : x ∈ (vertices G Aᶜ c)ᶜ) :=
    hclose (Classical.choice (hg.preconnected x u)) (mem_compl.mp hx) hu
  refine ⟨?_, hall⟩
  intro x hx
  obtain ⟨y, hy, h⟩ := hall x hx
  exact hdeep y hy (mem_cloud.mpr (h.mono (by omega)))

end ComponentDistance

section NearLink
open Direct FiniteMultiGraph FiniteMultiGraph.ExteriorComponents
open FiniteMultiGraph.SeedPairCorrelation

private theorem spread {V : Type} {H : SimpleGraph V} (hc : H.Connected)
    (P : V → Prop) (step : ∀ u v, H.Adj u v → P u → P v) (u v : V) : P u → P v := by
  obtain ⟨w⟩ := hc u v
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun hu => ih (step _ _ h hu)

/-- Outside the exceptional component every vertex is close to C or D.
A second link must pass from one neighborhood to the other. -/
theorem near_link (G : FiniteMultiGraph) (C D : Finset G.Vertex) (s : ℕ) (hs : 26000 ≤ s)
    (hd : Disjoint C D) (c : Component G (C ∪ D)ᶜ)
    (hclose : ∀ x ∈ (vertices G (C ∪ D)ᶜ c)ᶜ, ∃ y ∈ C ∪ D, Near G ∅ (s/32-1) y x)
    (hl : 2 ≤ Nat.card (Links G C D)) :
    ∃ x ∈ C, ∃ y ∈ D, Near G ∅ (2*(s/32)) x y := by
  classical
  by_cases he : (G.directLabels C D).Nonempty
  · obtain ⟨e, he⟩ := he
    have h := Near.edge G ∅ (e := e) (by simp)
    rcases (G.mem_directLabels C D e).mp he with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨_, hx, _, hy, h.mono (by omega)⟩
    · exact ⟨_, hx, _, hy, h.symm.mono (by omega)⟩
  have count := hl.trans (links_card_le_direct_add_exterior G C D hd)
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, zero_add] at count
  obtain ⟨d, hlink, hdc⟩ := Finset.exists_mem_ne count c
  obtain ⟨⟨x, hx, u, hu, hxu⟩, ⟨y, hy, v, hv, hyv⟩⟩ := (Finset.mem_filter.mp hlink).2
  have edge {a b : G.Vertex} (h : G.toSimpleGraph.Adj a b) : Near G ∅ 1 a b := by
    obtain ⟨hne, e, he⟩ := h
    exact ⟨.cons ⟨hne, e, by simp, he⟩ .nil, le_rfl⟩
  by_contra far
  let P (t : ↥(vertices G (C ∪ D)ᶜ d)) := ∃ a ∈ C, Near G ∅ (s/32-1) a t.val
  have pv : P ⟨v, hv⟩ := by
    refine spread (vertices_connected G (C ∪ D)ᶜ d) P ?_ ⟨u, hu⟩ ⟨v, hv⟩
      ⟨x, hx, (edge hxu).mono (by omega)⟩
    rintro i j hij ⟨a, ha, hi⟩
    have hj := Finset.disjoint_left.mp (vertices_disjoint G (C ∪ D)ᶜ hdc) j.property
    obtain ⟨b, hb, hbj⟩ := hclose j.val (Finset.mem_compl.mpr hj)
    rcases Finset.mem_union.mp hb with h | h
    · exact ⟨b, h, hbj⟩
    · have step : Near G ∅ 1 i.val j.val := edge hij
      exact (far ⟨a, ha, b, h, ((hi.trans step).trans hbj.symm).mono (by omega)⟩).elim
  obtain ⟨a, ha, hav⟩ := pv
  exact far ⟨a, ha, y, hy, (hav.trans (edge hyv).symm).mono (by omega)⟩

end NearLink

section LinkCount

open FiniteMultiGraph ExteriorComponents SeedPairCorrelation Finset

private theorem cut_direct (G : FiniteMultiGraph) (C D : Finset G.Vertex) (hd : Disjoint C D) :
    (G.cutEdges (C ∪ D)ᶜ).card + 2 * (G.directLabels C D).card =
      (G.cutEdges C).card + (G.cutEdges D).card := by
  have hi : G.cutEdges C ∩ G.cutEdges D = G.directLabels C D := by
    ext e
    have hs : G.src e ∈ C → G.src e ∉ D := fun h => disjoint_left.mp hd h
    have ht : G.dst e ∈ C → G.dst e ∉ D := fun h => disjoint_left.mp hd h
    simp only [mem_inter, FiniteMultiGraph.cutEdges, mem_filter, mem_univ, true_and,
      FiniteMultiGraph.mem_directLabels]
    tauto
  have hu : G.cutEdges (C ∪ D)ᶜ = (G.cutEdges C ∪ G.cutEdges D) \ G.directLabels C D := by
    ext e
    have hs : G.src e ∈ C → G.src e ∉ D := fun h => disjoint_left.mp hd h
    have ht : G.dst e ∈ C → G.dst e ∉ D := fun h => disjoint_left.mp hd h
    simp only [mem_sdiff, FiniteMultiGraph.cutEdges, mem_filter, mem_univ, true_and,
      mem_compl, mem_union, FiniteMultiGraph.mem_directLabels]
    tauto
  rw [hu, ← hi, two_mul, ← add_assoc, card_sdiff_add_card_eq_card
    (inter_subset_left.trans subset_union_left), card_union_add_card_inter]

/-- The two attachments use different labels. Only one crosses the cut of C. -/
private theorem two_edges (G : FiniteMultiGraph) (C D : Finset G.Vertex) (hd : Disjoint C D)
    (c : Component G (C ∪ D)ᶜ) (hc : BothAttached G C D c) :
    2 ≤ (G.cutEdges (vertices G (C ∪ D)ᶜ c)).card := by
  let X := vertices G (C ∪ D)ᶜ c
  have edge {u x} (hu : u ∈ C ∪ D) (hx : x ∈ X) (h : G.toSimpleGraph.Adj u x) :
      ∃ e ∈ G.cutEdges X, (e ∈ G.cutEdges C ↔ u ∈ C) := by
    have hu' : u ∉ X := fun h => mem_compl.mp (vertices_subset G _ c h) hu
    have hx' : x ∉ C := fun h => mem_compl.mp (vertices_subset G _ c hx) (mem_union_left _ h)
    obtain ⟨_, e, he⟩ := h
    refine ⟨e, ?_⟩
    rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [cutEdges, hs, ht, hu', hx', hx]
  obtain ⟨⟨u, hu, x, hx, hux⟩, ⟨v, hv, y, hy, hvy⟩⟩ := hc
  obtain ⟨e, he, heC⟩ := edge (mem_union_left _ hu) hx hux
  obtain ⟨f, hf, hfC⟩ := edge (mem_union_right _ hv) hy hvy
  apply one_lt_card.mpr
  exact ⟨e, he, f, hf, fun h => disjoint_left.mp hd (hfC.mp (h ▸ heC.mpr hu)) hv⟩

/-- Save the cut of c. All other links use two edges from the original cuts. -/
private theorem link_charge (G : FiniteMultiGraph) (C D : Finset G.Vertex) (hd : Disjoint C D)
    (c : Component G (C ∪ D)ᶜ) :
    (G.cutEdges (vertices G (C ∪ D)ᶜ c)).card + 2 * Nat.card (Links G C D) ≤
      (G.cutEdges C).card + (G.cutEdges D).card + 2 := by
  classical
  let S := exteriorLinks G C D
  let f := fun d => (G.cutEdges (vertices G (C ∪ D)ᶜ d)).card
  have h : f c + 2 * (S.erase c).card ≤ (G.cutEdges (C ∪ D)ᶜ).card := calc
    _ = f c + ∑ _ ∈ S.erase c, 2 := by simp [Nat.mul_comm]
    _ ≤ f c + ∑ d ∈ S.erase c, f d := Nat.add_le_add_left (sum_le_sum fun d hd' =>
      two_edges G C D hd d (mem_filter.mp (mem_erase.mp hd').2).2) _
    _ ≤ f c + ∑ d ∈ univ.erase c, f d := Nat.add_le_add_left
      (sum_le_sum_of_subset (erase_subset_erase c (subset_univ S))) _
    _ = ∑ d, f d := add_sum_erase _ f (mem_univ c)
    _ ≤ _ := sum_cut_card_le G _
  have hS := pred_card_le_card_erase (s := S) (a := c)
  have hL := links_card_le_direct_add_exterior G C D hd
  have hCD := cut_direct G C D hd
  unfold S f at h
  unfold S at hS
  omega

private theorem few_branches (s n b : ℕ) (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800))
    (hn : n ≤ 7000*s) (h : (s-1)*b ≤ n * Nat.log 2 n) : 800*b ≤ n := by
  have hl := Nat.log_mono_right (b := 2) (hn.trans hb)
  rw [Nat.log_pow (by decide)] at hl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s-1 by omega)
  calc
    (s-1)*(800*b) = ((s-1)*b)*800 := by ac_rfl
    _ ≤ (n*((s-1)/800))*800 := Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ hl))
    _ ≤ (s-1)*n := by
      rw [Nat.mul_assoc, Nat.mul_comm (s-1) n]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

/-- Outside the one large component, each link costs two units of excess degree. -/
theorem link_count (G : FiniteMultiGraph) (H C D : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800))
    (hbr : Branch G H s) (hA : C ∪ D ⊆ H) (hd : Disjoint C D)
    (hC : C.card ≤ 384*s) (hD : D.card ≤ 384*s)
    (hcc : (G.cutEdges C).card ≤ C.card) (hdc : (G.cutEdges D).card ≤ D.card)
    (c : Component G (C ∪ D)ᶜ) (hu : (vertices G (C ∪ D)ᶜ c)ᶜ ⊆ H)
    (hsize : (H \ vertices G (C ∪ D)ᶜ c).card < 16*(384*s)) :
    Nat.card (Links G C D) ≤ s/2+1 := by
  let X := vertices G (C ∪ D)ᶜ c
  have hY : H \ X = Xᶜ := by
    ext v
    rw [mem_sdiff, ← mem_compl]
    exact ⟨And.right, fun hv => ⟨hu hv, hv⟩⟩
  have hsub : C ∪ D ⊆ H \ X := fun _ hv => mem_sdiff.mpr
    ⟨hA hv, fun hx => mem_compl.mp (vertices_subset G _ c hx) hv⟩
  have hlo := card_le_card hsub
  rw [hY, card_union_of_disjoint hd] at hlo
  rw [hY] at hsize
  have hfew := few_branches s _ _ hs hb (show Xᶜ.card ≤ 7000*s by omega) (hbr _ hu)
  have hsum := G.sum_region_degree Xᶜ
  simp only [hc, sum_const, smul_eq_mul, G.cutEdges_compl] at hsum
  have hlinks := link_charge G C D hd c
  simp only [X] at hlo hfew hsum
  omega

end LinkCount

section Geometry
open Finset

private theorem restrict_long {G : FiniteMultiGraph} {W J : Finset G.Vertex} {s : ℕ}
    (hg : Long G J s) (hw : W ⊆ J) : Long G W s := by
  intro C hC
  apply hg C
  intro e he
  obtain ⟨h, h₁, h₂⟩ := mem_filter.mp (hC he)
  exact mem_filter.mpr ⟨h, hw h₁, hw h₂⟩

/-- In the interior of a minimal region, at most one link between
disjoint cycles can go through the large component of their complement. -/
theorem geometry (G : FiniteMultiGraph) (J : Finset G.Vertex) (s : ℕ)
    (hG : G.toSimpleGraph.Connected) (hc : ∀ v, G.degree v = 3)
    (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800))
    (hg : Long G J s) (hj : 16*(384*s) ≤ J.card)
    (hd : (G.cutEdges J).card * (2:ℝ)^(s/5) ≤ J.card) :
    ∃ K ⊆ J, 0 < K.card ∧ (G.cutEdges K).card * (2:ℝ)^(s/10) ≤ K.card ∧
      BallUpper G s ∧ LocalLinks G K s := by
  have branch : Branch G J s :=
    fun W hw => branching G W s (fun v => (hc v).le) (restrict_long hg hw)
  obtain ⟨H, hH, hh, hdH, hsplit⟩ := region G J s hc hs hb branch hj hd
  obtain ⟨hu, hl⟩ := balls G H s hc hs hb (restrict_long hg hH)
  obtain ⟨K, hK, hk, hdeep, hdK⟩ := interior G H s hc hs hh hdH hu
  refine ⟨K, hK.trans hH, hk, hdK, hu, ?_⟩
  intro C D hC hD disj c d cc dc hlinks
  have hA := union_subset hC hD
  have size := card_union_of_disjoint disj
  have cut : (G.cutEdges (C ∪ D)).card ≤ (C ∪ D).card := by
    rw [size]
    exact (G.cut_union_card_le C D).trans (Nat.add_le_add cc dc)
  obtain ⟨u, small⟩ := large_component G H (C ∪ D) s hc hs hh hsplit
    (hA.trans hK) (by omega) cut
  obtain ⟨sub, near⟩ := small_close G H (C ∪ D) s hG hs
    (fun x hx => hdeep x (hA hx)) hl u small
  exact ⟨link_count G H C D s hc hs hb (fun W hw => branch W (hw.trans hH))
    (hA.trans hK) disj c d cc dc u sub small, near_link G C D s hs disj u near hlinks⟩

end Geometry

end Erdos1016.Strong
