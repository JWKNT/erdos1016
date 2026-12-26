import Erdos1016.Pancyclic.Supporting.SelectionRule

/-! # A translation that hits one of the selected circuits -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

section Drawing
open Finset

private lemma chord {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {u n : ℕ} (h : u ≤ n) :
    (u : ℝ) * (1 - q ^ n) ≤ n * (1 - q ^ u) := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hsum : u * (q^n * (1-q)) ≤ 1 - q^u := by
      rw [← geom_sum_mul_neg q u, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hq')
      simpa [nsmul_eq_mul] using
        (sum_le_sum (s := range u) (f := fun _ => q^n) (g := fun i => q^i)
          fun i hi => pow_le_pow_of_le_one hq hq' ((mem_range.mp hi).le.trans hn))
    rw [pow_succ, Nat.cast_succ]
    linarith only [hsum, ih]

private lemma swapCount {X Y : Type} [Fintype X] [Fintype Y] (p : X → Y → Prop) :
    (∑ x, (Nat.card {y // p x y} : ℝ)) = ∑ y, (Nat.card {x // p x y} : ℝ) := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  exact sum_comm

private lemma misses {I : Type} [Fintype I] (R : I → Type)
    [∀ i, Fintype (R i)] [DecidableEq I] (b : ℕ) (hR : ∀ i, Fintype.card (R i) ≤ 2^b)
    (ok : ∀ i, R i → Prop) :
    (Nat.card {f : ∀ i, R i // ¬ ∃ i, ok i (f i)} : ℝ) ≤
      Fintype.card (∀ i, R i) * (1 - 1 / (2 : ℝ)^b) ^ Nat.card {i // ∃ r, ok i r} := by
  classical
  have he : {f : ∀ i, R i // ¬ ∃ i, ok i (f i)} ≃ ∀ i, {r // ¬ ok i r} :=
    (Equiv.subtypeEquivRight fun _ => not_exists).trans
      (Equiv.subtypePiEquivPi (p := fun i r => ¬ ok i r))
  rw [Nat.card_congr he, Nat.card_pi, Fintype.card_pi, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.cast_prod, Nat.cast_prod, ← prod_const, prod_filter,
    ← prod_mul_distrib]
  refine prod_le_prod (fun i _ => by positivity) fun i _ => ?_
  rw [Nat.card_eq_fintype_card]
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have hlt := Fintype.card_subtype_lt (p := fun r => ¬ ok i r) (not_not.mpr hr)
    have hm : (Fintype.card {r // ¬ ok i r} : ℝ) + 1 ≤ Fintype.card (R i) := by
      exact_mod_cast hlt
    have hb : (Fintype.card (R i) : ℝ) / 2^b ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast hR i)
    rw [mul_sub, mul_one, mul_one_div]
    linarith only [hm, hb]
  · rw [mul_one]
    exact_mod_cast Fintype.card_subtype_le _

/-- A fixed assignment matches at least the lower bound obtained by independent draws. -/
theorem drawing {I Z : Type} [Fintype I] [Fintype Z] (R : I → Type)
    [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] (b : ℕ)
    (hR : ∀ i, Fintype.card (R i) ≤ 2^b) (ok : ∀ i, R i → Z → Prop)
    (h : ∀ i, Fintype.card Z ≤ 2 * Nat.card {z : Z // ∃ r : R i, ok i r z}) :
    ∃ f : ∀ i, R i, (1/2 : ℝ) * (1 - (1 - 1 / (2 : ℝ)^b) ^ Fintype.card I) *
      Fintype.card Z ≤ (Nat.card {z : Z // ∃ i, ok i (f i) z} : ℝ) := by
  classical
  let Y := ∀ i, R i
  let q := 1 - 1 / (2 : ℝ)^b
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hq' : q ≤ 1 := sub_le_self _ (by positivity)
  by_cases hn : Fintype.card I = 0
  · exact ⟨Classical.arbitrary Y, by rw [hn, pow_zero, sub_self, mul_zero, zero_mul]; positivity⟩
  let m := Fintype.card I
  let t := (1/2 : ℝ) * (1 - q^m) * Fintype.card Z
  let u (z : Z) := Nat.card {i // ∃ r, ok i r z}
  let p (f : Y) (z : Z) := ∃ i, ok i (f i) z
  have elig : (m : ℝ) * Fintype.card Z ≤ 2 * ∑ z, (u z : ℝ) := by
    unfold u
    rw [swapCount (fun z i => ∃ r, ok i r z), mul_sum]
    simpa [m, nsmul_eq_mul] using sum_le_sum (s := univ) (f := fun _ => (Fintype.card Z : ℝ))
      (g := fun i => 2 * (Nat.card {z // ∃ r, ok i r z} : ℝ)) (fun i _ => by dsimp only; exact_mod_cast h i)
  have per (z : Z) : (u z : ℝ) * (1 - q^m) * Fintype.card Y ≤
      m * (Nat.card {f : Y // p f z} : ℝ) := by
    have hu : u z ≤ m := by
      unfold u m
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _
    have hb : (Nat.card {f : Y // ¬ p f z} : ℝ) ≤ Fintype.card Y * q ^ u z :=
      misses R b hR (fun i r => ok i r z)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Nat.cast_sub (Fintype.card_subtype_le _)] at hb
    rw [Nat.card_eq_fintype_card (α := {f : Y // p f z})]
    linarith only [mul_le_mul_of_nonneg_right (chord hq hq' hu)
        (Nat.cast_nonneg (α := ℝ) (Fintype.card Y)),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) m)]
  refine exists_le_of_sum_le (s := univ) (f := fun _ : Y => t)
    (g := fun f => (Nat.card {z // p f z} : ℝ)) univ_nonempty ?_ |>.imp fun f hf => hf.2
  rw [sum_const, card_univ, nsmul_eq_mul, swapCount p]
  have hs := sum_le_sum (s := univ) (fun z _ => per z)
  rw [← sum_mul, ← sum_mul, ← mul_sum] at hs
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by exact_mod_cast Nat.pos_of_ne_zero hn)
  dsimp only [t]
  have hnq := sub_nonneg.mpr (pow_le_one₀ hq hq' (n := m))
  linarith only [hs, mul_le_mul_of_nonneg_right elig
    (mul_nonneg hnq (Nat.cast_nonneg (α := ℝ) (Fintype.card Y)))]

end Drawing

section Translation

variable {J : FiniteMultiGraph} {B : Finset J.Edge} {S : Finset (Finset J.Edge)}
    {P : Finset J.Vertex} {L : ℕ}

/-- Each row changes just one of the prescribed restrictions. -/
private theorem assemble (hB : verts J B ⊆ P) (hs : Packing J P L S)
    (w : ↥S → J.EdgeWord) (hw : ∀ C, canExtend J B S C.val (w C)) :
    ∃ y ∈ J.CycleSpace, (∀ e ∈ B, y e = 0) ∧ ∀ C : ↥S, ∀ e ∈ C.val, y e = 1 + w C e := by
  classical
  unfold canExtend at hw
  choose v hv hb hvC hvD using hw
  let row (C : ↥S) : J.EdgeWord := (fun e => if e ∈ C.val then 1 else 0) + v C
  have src {E : Finset J.Edge} {e} (he : e ∈ E) : J.src e ∈ verts J E :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem J.src he)
  refine ⟨∑ C, row C, Submodule.sum_mem _ (fun C _ =>
    J.CycleSpace.add_mem (hs.1 C.val C.property).1.2.1 (hv C)), ?_, ?_⟩
  · intro e he
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun C _ => ?_
    have hn : e ∉ C.val := fun hc =>
      Finset.disjoint_left.mp (hs.1 C.val C.property).2.2 (src hc) (hB (src he))
    simp [row, hn, hb C e he]
  · intro C e he
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem C (Finset.mem_univ C)]
    · simp [row, he, hvC C e he]
    intro D _ hD
    have hn : e ∉ D.val := fun hd =>
      Finset.disjoint_left.mp (hs.2 D.property C.property (mt Subtype.ext hD)) (src hd) (src he)
    simp [row, hn, hvD D C.val C.property (mt Subtype.ext hD.symm) e he]

/-- Matching on one cycle blocks a positive fraction of the extensions simultaneously. -/
theorem translate (J : FiniteMultiGraph) (B : Finset J.Edge) (U : Submodule F₂ J.EdgeWord)
    (hU : U ≤ J.CycleSpace) (hz : ∀ x ∈ U, ∀ e ∈ B, x e = 0)
    (P : Finset J.Vertex) (hB : verts J B ⊆ P) (A : Finset (Finset J.Edge)) (L b : ℕ)
    (hL : 0 < L) (hN : 8*L ≤ A.card) (ha : Packing J P L A)
    (ho : ∀ C ∈ A, options J U C ≤ 2 ^ b) :
    ∃ y ∈ J.CycleSpace, (∀ e ∈ B, y e = 0) ∧
      (1 / 2 : ℝ) * (1 - (1 - 1 / (2 : ℝ) ^ b) ^ (A.card / (16*L))) * (Nat.card U : ℝ) ≤
        (Nat.card {z : U // hit J A (y + z.val)} : ℝ) := by
  classical
  obtain ⟨S, hS, hn, hsmall⟩ := select_cycles J B P hB A L hL hN ha
  have hs : Packing J P L S := ⟨fun C hc => ha.1 C (hS hc),
    ha.2.mono hS⟩
  let eligible (C : ↥S) (z : U) := canExtend J B S C.val z.val
  let r (C : ↥S) (z : U) (e : ↥C.val) := z.val e.val
  let R (C : ↥S) := Set.range fun z : {z : U // eligible C z} => r C z.val
  letI : Fintype U := Fintype.ofFinite _
  letI : ∀ C, Fintype ↥(R C) := fun _ => Fintype.ofFinite _
  letI : ∀ C, Nonempty ↥(R C) := fun C =>
    ⟨⟨r C 0, ⟨⟨0, 0, J.CycleSpace.zero_mem, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ _ _ => rfl⟩, rfl⟩⟩⟩
  have hr (C) : Fintype.card ↥(R C) ≤ 2 ^ b := by
    rw [← Nat.card_eq_fintype_card]
    apply le_trans _ (ho C.val (hS C.property))
    change Nat.card (R C) ≤ Nat.card (Set.range (r C))
    exact Nat.card_mono (Set.toFinite _) (by rintro x ⟨z, rfl⟩; exact ⟨z.val, rfl⟩)
  let ok (C) (a : ↥(R C)) (z : U) := r C z = a.val
  have hok (C) : Fintype.card U ≤ 2 * Nat.card {z : U // ∃ a, ok C a z} := by
    rw [← Nat.card_eq_fintype_card]
    apply le_trans (half_extend J B U hU hz P hB S L hs C.val C.property
      (hsmall C.val C.property))
    apply Nat.mul_le_mul_left
    exact Nat.card_le_card_of_injective
      (fun z => ⟨z.val, ⟨r C z.val, z, rfl⟩, rfl⟩) (fun _ _ h => by have hh := congrArg Subtype.val h; exact Subtype.ext hh)
  obtain ⟨f, hf⟩ := drawing (fun C => ↥(R C)) b hr ok hok
  choose a ha' using show ∀ C, ∃ z : {z : U // eligible C z}, r C z.val = (f C).val from
    fun C => (f C).property
  obtain ⟨y, hy, hyB, hyC⟩ := assemble hB hs (fun C => (a C).val.val) (fun C => (a C).property)
  refine ⟨y, hy, hyB, ?_⟩
  have hhit (z : U) (h : ∃ C, ok C (f C) z) : hit J A (y + z.val) := by
    obtain ⟨C, hc⟩ := h
    refine ⟨C.val, hS C.property, fun e he => ?_⟩
    have heq : (a C).val.val e = z.val e := congrFun ((ha' C).trans hc.symm) ⟨e,he⟩
    have hbit : z.val e + z.val e = 0 := by
      rw [← two_mul, show (2 : F₂) = 0 by decide, zero_mul]
    rw [Pi.add_apply, hyC C e he, heq, add_assoc, hbit, add_zero]
    exact one_ne_zero
  refine le_trans ?_ (hf.trans ?_)
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hq : 1 / (2 : ℝ)^b ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (pow_le_pow_of_le_one (sub_nonneg.mpr hq) (sub_le_self _ (by positivity)) hn) _) (by norm_num))
      (by positivity)
  · exact_mod_cast Nat.card_le_card_of_injective
      (fun z : {z : U // ∃ i, ok i (f i) z} =>
        (⟨z.val, hhit z.val z.property⟩ : {z : U // hit J A (y + z.val)}))
      (fun _ _ h => by have hh := congrArg Subtype.val h; exact Subtype.ext hh)

end Translation

end Erdos1016.Direct
