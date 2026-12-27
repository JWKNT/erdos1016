module

public import Erdos1016.Pancyclic.Supporting.ExactMaximumSupport.CubicReduction.MinimalCycles
public import Erdos1016.Pancyclic.Supporting.Extremal.Capacity.CycleLengths

@[expose] public section

/-! # The first saving from a triangle and a square -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Strong

section SquareBase

/-- A cycle has no proper nonzero even subword. -/
theorem cycle_eq (G : PhysicalGraph) {x y : G.CycleSpace} (hx : G.IsCycleWord x.1)
    (hy : y ≠ 0) (h : G.edgeSupport y.1 ⊆ G.edgeSupport x.1) : x = y := by
  apply Subtype.ext
  exact (ExactMaximumSupport.CubicReduction.physical_even_subword_eq G ⟨x.1, hx⟩ y
    (fun he => hy (Subtype.ext he)) fun e he => (Finset.mem_filter.mp
      (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))).2).symm

end SquareBase

section SquarePair
open Finset PhysicalGraph

/-- If both members of a pair give distinct lengths, each meets the square oddly. -/
private theorem square_odd (G : PhysicalGraph) (F x y : G.CycleSpace)
    (hF : F ≠ 0) (hf : G.wordLength F.1 = 4)
    (hx : G.IsCycleWord x.1) (hy : G.IsCycleWord y.1)
    (he : y + F = x) (hl : G.wordLength x.1 ≠ G.wordLength y.1) :
    ∑ e ∈ G.edgeSupport F.1, x.1 e = 1 := by
  let S := G.edgeSupport F.1
  have four : S.card = 4 := hf
  have hFF : F + F = 0 := Subtype.ext (BoundaryTrace.word_add_self F.1)
  have small (z : G.CycleSpace) (hz : G.IsCycleWord z.1) (hn : z ≠ F) :
      (S ∩ G.edgeSupport z.1).card < 4 := by
    rw [← four]
    apply card_lt_card
    exact ⟨inter_subset_left, fun h => hn (cycle_eq G hz hF (h.trans inter_subset_right))⟩
  have a := small x hx fun h => hy.1 (congrArg Subtype.val
    (add_right_cancel (show y + F = 0 + F by rw [he, h, zero_add])))
  have b := small y hy fun h => hx.1 (congrArg Subtype.val
    (show x = 0 by rw [← he, h, hFF]))
  have outside : G.edgeSupport x.1 \ S = G.edgeSupport y.1 \ S := by
    ext e
    by_cases h : e ∈ S
    · simp [h]
    have h0 : F.1 e = 0 := by simpa [S, edgeSupport] using h
    simp [← he, edgeSupport, h0]
  have inside : S \ G.edgeSupport x.1 = S ∩ G.edgeSupport y.1 := by
    ext e
    by_cases h : e ∈ S
    · have h1 := (FiniteMultiGraph.f2_eq_zero_or_one (F.1 e)).resolve_left (mem_filter.mp h).2
      rcases FiniteMultiGraph.f2_eq_zero_or_one (y.1 e) with h' | h' <;>
        simp [h, ← he, edgeSupport, h1, h', BoundaryTrace.bit_add_self]
    · simp [h]
  have hc := card_sdiff_add_card_inter S (G.edgeSupport x.1)
  rw [inside, four] at hc
  unfold wordLength at hl
  have hd := card_sdiff_add_card_inter (G.edgeSupport x.1) S
  rw [outside, inter_comm] at hd
  have hd' := card_sdiff_add_card_inter (G.edgeSupport y.1) S
  rw [inter_comm] at hd'
  change ∑ e ∈ S, x.1 e = 1
  have hsum : ∑ e ∈ S, x.1 e = ((S ∩ G.edgeSupport x.1).card : F₂) := by
    rw [← filter_mem_eq_inter, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    rcases FiniteMultiGraph.f2_eq_zero_or_one (x.1 e) with h | h <;> simp [h, edgeSupport]
  rw [hsum]
  have : (S ∩ G.edgeSupport x.1).card = 1 ∨ (S ∩ G.edgeSupport x.1).card = 3 := by omega
  rcases this with h | h <;> rw [h] <;> decide

theorem squarePair (G : PhysicalGraph) (F : G.CycleSpace) (hF : G.IsCycleWord F.1)
    (hf : G.wordLength F.1 = 4) (X : Finset G.CycleSpace) (hX : ∀ x ∈ X, G.IsCycleWord x.1)
    (hi : Set.InjOn (fun x : G.CycleSpace => G.wordLength x.1) ↑X) :
    2 * (X ∩ X.image (fun x => x + F)).card ≤ 2 ^ G.cycleRank := by
  classical
  let Y := X ∩ X.image (fun x => x + F)
  have h0 : F ≠ 0 := fun h => hF.1 (congrArg Subtype.val h)
  have odd (x : G.CycleSpace) (hx : x ∈ Y) : ∑ e ∈ G.edgeSupport F.1, x.1 e = 1 := by
    obtain ⟨hx, hy⟩ := mem_inter.mp hx
    obtain ⟨y, hy, he⟩ := mem_image.mp hy
    exact square_odd G F x y h0 hf (hX x hx) (hX y hy) he fun h =>
      h0 (add_left_cancel (show y + F = y + 0 by rw [he, hi hx hy h, add_zero]))
  obtain h | ⟨z, hz⟩ := Y.eq_empty_or_nonempty
  · change 2 * Y.card ≤ _
    simp [h]
  have dis : Disjoint Y (Y.image fun x => x - z) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y, hY, rfl⟩ := mem_image.mp hy
    have h := odd _ hx
    change ∑ e ∈ G.edgeSupport F.1, (y.1 e - z.1 e) = 1 at h
    rw [sum_sub_distrib, odd y hY, odd z hz, sub_self] at h
    exact zero_ne_one h
  have hc := card_le_univ (Y ∪ Y.image fun x => x - z)
  rw [card_union_of_disjoint dis, card_image_of_injective _ (fun _ _ h =>
    sub_left_inj.mp h), G.cycleSpace_card, ← two_mul] at hc
  exact hc

end SquarePair

section Square
open Finset PhysicalGraph

/-- Both members of a discarded pair contain a common proper nonzero even subword. -/
private theorem discarded (G : PhysicalGraph) (A F : G.CycleSpace)
    (hA : G.IsCycleWord A.1) (hF : G.IsCycleWord F.1)
    (ha : G.wordLength A.1 = 3) (hf : G.wordLength F.1 = 4) :
    ∃ D : Finset G.CycleSpace, 2 ^ G.cycleRank ≤ 64 * D.card + 128 ∧
      ∀ x ∈ D, ¬ G.IsCycleWord x.1 ∧ ¬ G.IsCycleWord (x + F).1 := by
  classical
  let E := G.edgeSupport A.1 ∪ G.edgeSupport F.1
  let f : G.CycleSpace →ₗ[F₂] G.RestrictedWord E :=
    ⟨⟨fun x => G.restrictWord E x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let B := (univ : Finset (LinearMap.ker f)).erase 0
  let S := B.image (fun z => z.1 + A)
  have h0 (z : LinearMap.ker f) : f z.val = 0 := LinearMap.mem_ker.mp z.property
  have ho (e) (he : e ∉ E) : A.1 e = 0 ∧ F.1 e = 0 := by
    simpa [E, edgeSupport, not_or] using he
  have hFF : F + F = 0 := Subtype.ext (BoundaryTrace.word_add_self _)
  have hbad (z : LinearMap.ker f) (hz : z ∈ B) (v : G.CycleSpace)
      (hv : v ≠ 0) (hvo : ∀ e, e ∉ E → v.1 e = 0) : ¬ G.IsCycleWord (z.1 + v).1 := by
    intro hc
    have he : z.1 + v = z.1 := by
      apply cycle_eq G hc (fun h => (mem_erase.mp hz).1 (Subtype.ext h))
      intro e he
      have hn := (mem_filter.mp he).2
      have he' : e ∉ E := fun h => hn (congrFun (h0 z) ⟨e, h⟩)
      exact mem_filter.mpr ⟨mem_univ _, by change z.1.1 e + v.1 e ≠ 0; rwa [hvo _ he', add_zero]⟩
    exact hv (add_left_cancel (he.trans (add_zero z.1).symm))
  have hn : A + F ≠ 0 := by
    intro h
    have h' := add_right_cancel (h.trans hFF.symm)
    rw [h', hf] at ha
    contradiction
  have hs (x) (hx : x ∈ S) : ¬ G.IsCycleWord x.1 ∧ ¬ G.IsCycleWord (x + F).1 := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    rw [add_assoc]
    exact ⟨hbad z hz A (fun h => hA.1 (congrArg Subtype.val h)) (fun e he => (ho e he).1),
      hbad z hz (A + F) hn fun e he => by
        change A.1 e + F.1 e = 0
        rw [(ho e he).1, (ho e he).2, add_zero]⟩
  refine ⟨S ∪ S.image (fun x => x + F), ?_, ?_⟩
  · have hd : Disjoint S (S.image fun x => x + F) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      obtain ⟨y, hy, h⟩ := mem_image.mp hy
      obtain ⟨z', _, rfl⟩ := mem_image.mp hy
      have he := congrArg f h
      simp only [map_add, h0, zero_add] at he
      have hzero := add_left_cancel (he.trans (add_zero (f A)).symm)
      have hext : G.extendWordLinear E (f F) = F.1 :=
        G.extend_restrict_of_outside_zero E F.1 (fun e he => (ho e he).2)
      rw [hzero, map_zero] at hext
      exact hF.1 hext.symm
    have hr := Fintype.card_le_of_injective (fun x : LinearMap.range f => x.1) Subtype.val_injective
    have hE : E.card ≤ 7 := by
      unfold wordLength at ha hf
      exact (card_union_le _ _).trans (by omega)
    have hcard : Fintype.card (G.RestrictedWord E) ≤ 128 := by
      simpa [RestrictedWord, RestrictedEdge, Fintype.card_fun, F₂] using
        (Nat.pow_le_pow_right (by decide : 0 < 2) hE)
    have hN : 2 ^ G.cycleRank ≤ 128 * Fintype.card (LinearMap.ker f) := by
      rw [← G.cycleSpace_card, BoundaryTrace.card_eq_card_range_mul_card_ker f,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_right _ (hr.trans hcard)
    have hS : S.card = B.card :=
      card_image_of_injective _ (fun _ _ h => Subtype.ext (add_right_cancel h))
    have hB : B.card + 1 = Fintype.card (LinearMap.ker f) :=
      (card_erase_add_one (mem_univ _)).trans card_univ
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    omega
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hs x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [add_assoc, hFF, add_zero]
    exact (hs y hy).symm

/-- Pair even words by toggling a square. Odd intersections allow two distinct
lengths, even intersections at most one. A triangle rules out whole pairs. -/
theorem square (G : PhysicalGraph) (L : ℕ) (hc : G.InitialCoverage L) :
    128 * L ≤ 95 * 2 ^ G.cycleRank + 512 := by
  classical
  by_cases hL : 4 ≤ L
  · have hex : ∀ l ∈ Icc 3 L, ∃ x : G.CycleSpace, G.IsCycleWord x.1 ∧ G.wordLength x.1 = l := by
      intro l hl
      obtain ⟨c, _, h⟩ := mem_image.mp (hc hl)
      exact ⟨⟨c.1, c.2.2.1⟩, c.2, h⟩
    choose! c hcycle hlen using hex
    let X := (Icc 3 L).image c
    have hX (x) (hx : x ∈ X) : G.IsCycleWord x.1 := by
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
      exact hcycle l hl
    have hinj : Set.InjOn (fun x : G.CycleSpace => G.wordLength x.1) ↑X := by
      intro x hx y hy h
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hy
      exact congrArg c ((hlen l hl).symm.trans (h.trans (hlen m hm)))
    have hXcard : X.card = (Icc 3 L).card := by
      apply card_image_of_injOn
      intro l hl m hm h
      rw [← hlen l hl, h, hlen m hm]
    have h3 : 3 ∈ Icc 3 L := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h4 : 4 ∈ Icc 3 L := mem_Icc.mpr ⟨by decide, hL⟩
    let F := c 4
    have hh := squarePair G F (hcycle 4 h4) (hlen 4 h4) X hX hinj
    obtain ⟨D, hd, hD⟩ := discarded G (c 3) F (hcycle 3 h3) (hcycle 4 h4) (hlen 3 h3) (hlen 4 h4)
    have hsub : X ∪ X.image (fun x => x + F) ⊆ Dᶜ := by
      intro x hx
      apply mem_compl.mpr
      intro h
      rcases mem_union.mp hx with hx | hx
      · exact (hD x h).1 (hX x hx)
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      apply (hD _ h).2
      rw [add_assoc, show F + F = 0 from Subtype.ext (BoundaryTrace.word_add_self _), add_zero]
      exact hX y hy
    have hcard := card_le_card hsub
    have ht := card_union_add_card_inter X (X.image fun x => x + F)
    rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at ht
    have hs := card_add_card_compl D
    rw [G.cycleSpace_card] at hs
    rw [Nat.card_Icc] at hXcard
    omega
  · omega

end Square

end Erdos1016.Strong
