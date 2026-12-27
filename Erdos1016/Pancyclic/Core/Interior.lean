module

public import Erdos1016.Pancyclic.Core.Regions

@[expose] public section

/-! # A region with no small separating cut -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Strong

section Balls

open Direct FiniteMultiGraph Finset

/-- Each new vertex uses a distinct edge of the preceding cut. -/
private theorem layer_card (G : FiniteMultiGraph) (x : G.Vertex) (r : ℕ) :
    (cloud G ∅ (r+1) x).card ≤ (cloud G ∅ r x).card + (G.cutEdges (cloud G ∅ r x)).card := by
  let A := cloud G ∅ r x
  let outer (e : G.Edge) := if G.src e ∈ A then G.dst e else G.src e
  suffices h : cloud G ∅ (r+1) x ⊆ A ∪ (G.cutEdges A).image outer from
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  intro y hy
  by_cases h : y ∈ A
  · exact mem_union_left _ h
  obtain ⟨p, hp⟩ := (mem_cloud.mp hy).symm
  cases p with
  | nil => exact (h (mem_cloud.mpr (Near.refl G ∅ _ r))).elim
  | @cons _ u _ hu q =>
    have hq : Near G ∅ r u x := ⟨q, Nat.le_of_succ_le_succ hp⟩
    have hm : u ∈ A := mem_cloud.mpr hq.symm
    obtain ⟨e, _, he⟩ := hu.2
    apply mem_union_right
    refine mem_image.mpr ⟨e, ?_, ?_⟩
    · rcases he with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [cutEdges, a, b, h, hm]
    · rcases he with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [outer, a, b, h, hm]

theorem ballsUpper (G : FiniteMultiGraph) (s : ℕ) (hc : ∀ v, G.degree v = 3) :
    BallUpper G s := by
  intro x
  have bound (r : ℕ) : (cloud G ∅ r x).card + 2 ≤ 3 * 2 ^ r ∧
      (cloud G ∅ r x).card ≤ (G.internalEdges (cloud G ∅ r x)).card + 1 := by
    induction r with
    | zero =>
      have h : cloud G ∅ 0 x = {x} := by
        ext y
        rw [mem_cloud, mem_singleton]
        simp only [Near, Nat.le_zero, SimpleGraph.Walk.exists_length_eq_zero_iff]
        exact eq_comm
      simp [h]
    | succ r ih =>
      have hcut := ball_edge_count G ∅ x r (by simp [verts])
      have hdeg := G.sum_region_degree (cloud G ∅ r x)
      simp only [hc, sum_const, smul_eq_mul] at hdeg
      have hg := layer_card G x r
      rw [pow_succ]
      omega
  exact le_trans (Nat.le_add_right _ 2) (bound _).1

/-- The large-girth hypothesis forces doubling up to the required radius. -/
theorem ballsLower (G : FiniteMultiGraph) (H : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s)
    (hb : 7000*s ≤ 2^((s-1)/800)) (hg : Long G H s) : BallLower G H s := by
  intro x hx
  have grow (r : ℕ) (hr : r ≤ s/32-1) : 2^r ≤ (cloud G ∅ r x).card := by
    induction r with
    | zero => exact card_pos.mpr ⟨x, mem_cloud.mpr (Near.refl _ _ _ _)⟩
    | succ r ih =>
      rw [pow_succ']
      refine (Nat.mul_le_mul_left _ (ih (by omega))).trans
        (ballGrowth_of_girth G ∅ x (s/32-1) (2*s) (by omega) r hr
          (fun v _ => hc v) (by simp [verts]) ?_)
      intro z hz hw hv
      by_contra hn
      obtain ⟨C, hC, hsub⟩ := shortCircuit G z hz hn
      refine (not_lt_of_ge ((card_le_card hsub).trans hw)) (hg C ?_ hC)
      intro e he
      have hem : e ∈ weight G z := hsub he
      exact mem_filter.mpr ⟨mem_univ _,
        hx (hv (mem_union_left _ (mem_image_of_mem G.src hem))),
        hx (hv (mem_union_right _ (mem_image_of_mem G.dst hem)))⟩
  exact (show 16 * (384*s) ≤ 2^((s-1)/800) by omega).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (s-1)/800 ≤ s/32-1)).trans
      (grow _ le_rfl))

theorem balls (G : FiniteMultiGraph) (H : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s)
    (hb : 7000*s ≤ 2^((s-1)/800)) (hg : Long G H s) :
    BallUpper G s ∧ BallLower G H s :=
  ⟨ballsUpper G s hc, ballsLower G H s hc hs hb hg⟩

end Balls

section Region
open Finset FiniteMultiGraph

/-- After a split, the separating edges are the only extra contributions.
Each of them occurs once on each side. -/
private theorem splitCuts (G : FiniteMultiGraph) {H B : Finset G.Vertex} (hb : B ⊆ H) :
    (G.cutEdges B).card + (G.cutEdges (H \ B)).card ≤
    (G.cutEdges H).card + 2 * (G.cutEdges B ∩ G.internalEdges H).card := by
  have hu : G.cutEdges B ∪ G.cutEdges (H \ B) ⊆
      G.cutEdges H ∪ (G.cutEdges B ∩ G.internalEdges H) := by
    intro e he
    have hs : G.src e ∈ B → G.src e ∈ H := fun h => hb h
    have ht : G.dst e ∈ B → G.dst e ∈ H := fun h => hb h
    simp only [cutEdges, internalEdges, mem_filter, mem_univ, mem_inter, mem_union,
      mem_sdiff, true_and] at he ⊢
    tauto
  have hi : G.cutEdges B ∩ G.cutEdges (H \ B) ⊆ G.cutEdges B ∩ G.internalEdges H := by
    intro e he
    have hs : G.src e ∈ B → G.src e ∈ H := fun h => hb h
    have ht : G.dst e ∈ B → G.dst e ∈ H := fun h => hb h
    simp only [cutEdges, internalEdges, mem_filter, mem_univ, mem_inter, mem_sdiff,
      true_and] at he ⊢
    tauto
  rw [← card_union_add_card_inter, two_mul, ← Nat.add_assoc]
  exact Nat.add_le_add ((card_le_card hu).trans (card_union_le _ _)) (card_le_card hi)

private theorem regionLarge (s v d e : ℕ) (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800))
    (hv : 16*(384*s) ≤ v) (hd : d*2^(s/5) ≤ 4*(384*s)*2^(s/5) + v)
    (hdeg : 3*v = 2*e + d) (hbr : (s-1) * (2*e - 2*v) ≤ v * Nat.log 2 v) :
    50*(384*s) < v ∧ d*2^(s/5) ≤ 2*v := by
  have hp : 4 ≤ 2^(s/5) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ s/5)
  have hhalf : 2*d ≤ v := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(s/5) by positivity)
    nlinarith only [hd, Nat.mul_le_mul_right (2^(s/5)) hv, Nat.mul_le_mul_left v hp]
  have hlog : s-1 ≤ 2 * Nat.log 2 v := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < v by omega)
    have h : v ≤ 2 * (2*e - 2*v) := by omega
    nlinarith only [hbr, Nat.mul_le_mul_left (s-1) h]
  have h : 7000*s * 2^(s/5) ≤ v := by
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      (s-1)/800 + s/5 ≤ Nat.log 2 v)).trans (Nat.pow_log_le_self 2 (by omega))
  constructor
  · have := (Nat.mul_le_mul_left (7000*s) hp).trans h
    omega
  · have := (Nat.mul_le_mul_right (2^(s/5)) (show 4*(384*s) ≤ 7000*s by omega)).trans h
    omega

/-- A smallest region with the additive boundary allowance has no small
cut with two large sides. Branching absorbs the allowance. -/
theorem region (G : FiniteMultiGraph) (J : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s)
    (hb : 7000*s ≤ 2^((s-1)/800)) (hbr : Branch G J s)
    (hj : 16*(384*s) ≤ J.card) (hd : (G.cutEdges J).card * (2:ℝ)^(s/5) ≤ J.card) :
    ∃ H ⊆ J, 50*(384*s) < H.card ∧ (G.cutEdges H).card * (2:ℝ)^(s/5) ≤
      2*H.card ∧ NoSplit G H s := by
  classical
  let q := 2^(s/5)
  let L := 384*s
  let good (A : Finset G.Vertex) := 16*L ≤ A.card ∧
    (G.cutEdges A).card * q ≤ 4*L*q + A.card
  have hJ : (G.cutEdges J).card * q ≤ J.card := by exact_mod_cast hd
  have hne : (J.powerset.filter good).Nonempty :=
    ⟨J, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hj, hJ.trans (Nat.le_add_left _ _)⟩⟩
  obtain ⟨H, hh, hmin⟩ := exists_min_image _ Finset.card hne
  obtain ⟨hh, hv, hdH⟩ := mem_filter.mp hh
  have hsub := mem_powerset.mp hh
  have hdeg := G.sum_region_degree H
  simp only [hc, sum_const, smul_eq_mul, Nat.mul_comm H.card] at hdeg
  obtain ⟨hne, hsmall⟩ := regionLarge s H.card _ _ hs hb hv hdH hdeg (hbr H hsub)
  refine ⟨H, hsub, hne, by exact_mod_cast hsmall, ?_⟩
  have bad (A : Finset G.Vertex) (hA : A ⊆ H) (ha : 16*L ≤ A.card) (hp : A.card < H.card) :
      4*L*q + A.card < (G.cutEdges A).card * q := by
    exact lt_of_not_ge fun h => not_le_of_gt hp
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hA.trans hsub), ha, h⟩))
  intro B hB hcut
  apply or_iff_not_imp_left.mpr
  intro h1
  by_contra h2
  have he := card_sdiff_add_card_eq_card hB
  have hl : 0 < L := by unfold L; omega
  have hb1 := bad B hB (le_of_not_gt h1) (by omega)
  have hb2 := bad (H \ B) sdiff_subset (le_of_not_gt h2) (by omega)
  have hsum : (G.cutEdges B).card + (G.cutEdges (H \ B)).card ≤
      (G.cutEdges H).card + 4*L := by
    apply (splitCuts G hB).trans
    unfold L
    omega
  have hm := Nat.mul_le_mul_right q hsum
  rw [Nat.add_mul, Nat.add_mul] at hm
  omega

end Region

section Interior

open Finset Direct FiniteMultiGraph

/-- A walk leaving the region reaches an endpoint of a cut edge. -/
private lemma meets_cut (G : FiniteMultiGraph) (H : Finset G.Vertex) {x y : G.Vertex}
    (p : (offGraph G ∅).Walk x y) (hx : x ∈ H) (hy : y ∉ H) :
    ∃ u ∈ verts G (G.cutEdges H), Near G ∅ p.length x u := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ H
    · obtain ⟨u, hu, hbu⟩ := ih hb hy
      have step : Near G ∅ 1 a b := ⟨.cons hab .nil, le_rfl⟩
      exact ⟨u, hu, (step.trans hbu).mono (by rw [SimpleGraph.Walk.length_cons]; omega)⟩
    refine ⟨a, ?_, Near.refl _ _ _ _⟩
    obtain ⟨e, _, he⟩ := hab.2
    have hcut : e ∈ G.cutEdges H := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rcases he with he | he <;> rw [he.1, he.2] <;> simp [hx, hb]
    rcases he with he | he
    · exact mem_union_left _ (mem_image.mpr ⟨e, hcut, he.1⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, hcut, he.2⟩)

private lemma cut_after_deletion (G : FiniteMultiGraph) (H D : Finset G.Vertex)
    (hc : ∀ v, G.degree v = 3) :
    (G.cutEdges (H \ D)).card ≤ (G.cutEdges H).card + 3 * D.card := by
  have hsub : G.cutEdges (H \ D) ⊆ G.cutEdges H ∪ G.cutEdges D := by
    intro e he
    simp only [cutEdges, mem_union, mem_filter, mem_univ, true_and, mem_sdiff] at he ⊢
    tauto
  have hs := G.sum_region_degree D
  rw [sum_congr rfl (fun v _ => hc v), sum_const, smul_eq_mul] at hs
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (by omega) _))

/-- Removing the balls and counting their incident edges costs less than the available margin. -/
private lemma interior_budget (s h k d c e : ℕ) (hs : 26000 ≤ s) (hh : 0 < h)
    (hc : c * 2^(s/5) ≤ 2*h) (hd : d ≤ 2*c * (3 * 2^(2*(s/32))))
    (hk : h ≤ k + d) (he : e ≤ c + 3*d) :
    0 < k ∧ e * 2^(s/10) ≤ k := by
  let p := 2^(2*(s/32))
  let t := 2^(s/10)
  have hp : 0 < p := Nat.pow_pos (by decide)
  have ht : 0 < t := Nat.pow_pos (by decide)
  have hpow : 64*p*t ≤ 2^(s/5) := by
    change 2^6 * 2^(2*(s/32)) * 2^(s/10) ≤ 2^(s/5)
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hbudget := (Nat.mul_le_mul_left c hpow).trans hc
  rw [show c * (64*p*t) = 64*(c*p*t) by ring] at hbudget
  have hd' : d ≤ 6*(c*p) := by
    refine hd.trans_eq ?_
    change 2*c*(3*p) = 6*(c*p)
    ring
  have hd'' := Nat.le_mul_of_pos_right (c*p) ht
  have hc' := Nat.le_mul_of_pos_right c hp
  have he' : e ≤ 19*(c*p) := by omega
  have he'' := Nat.mul_le_mul_right t he'
  rw [mul_assoc] at he''
  change 0 < k ∧ e*t ≤ k
  omega

/-- Remove the ambient balls around the endpoints of the cut edges of `H`. -/
theorem interior (G : FiniteMultiGraph) (H : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s) (hh : 50*(384*s) < H.card)
    (hd : (G.cutEdges H).card * (2:ℝ)^(s/5) ≤ 2*H.card) (hb : BallUpper G s) :
    ∃ K ⊆ H, 0 < K.card ∧ Deep G H K s ∧
      (G.cutEdges K).card * (2:ℝ)^(s/10) ≤ K.card := by
  let P := verts G (G.cutEdges H)
  let D := P.biUnion (cloud G ∅ (2*(s/32)))
  have hp : P.card ≤ 2 * (G.cutEdges H).card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hD := (card_biUnion_le_card_mul P (cloud G ∅ (2*(s/32)))
    (3 * 2^(2*(s/32))) (fun x _ => hb x)).trans (Nat.mul_le_mul_right _ hp)
  obtain ⟨hpos, hcut⟩ := interior_budget s H.card (H \ D).card D.card
    (G.cutEdges H).card (G.cutEdges (H \ D)).card hs (by omega) (by exact_mod_cast hd)
    hD card_le_card_sdiff_add_card (cut_after_deletion G H D hc)
  refine ⟨H \ D, sdiff_subset, hpos, ?_, by exact_mod_cast hcut⟩
  intro x hx y hy
  obtain ⟨hxH, hxD⟩ := mem_sdiff.mp hx
  by_contra hout
  obtain ⟨p, hp'⟩ := mem_cloud.mp hy
  obtain ⟨u, hu, hxu⟩ := meets_cut G H p hxH hout
  exact hxD (mem_biUnion.mpr ⟨u, hu, mem_cloud.mpr (hxu.symm.mono hp')⟩)

end Interior

end Erdos1016.Strong
