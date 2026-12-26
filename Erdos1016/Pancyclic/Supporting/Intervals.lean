import Erdos1016.Pancyclic.Supporting.Encoding

/-! # Separation of lengths and the two majority bounds -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

section GapScale

theorem eta_le_zeta (j : ℕ) : eta j ≤ 1 - zeta j := by
  have he : eps j ≤ 1 := by
    unfold eps
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hz : zeta j ≤ eps j / 2 := by
    unfold zeta
    refine div_le_div_of_nonneg_left (by unfold eps; positivity) (by norm_num) ?_
    exact le_self_pow₀ (by norm_num) (by decide)
  unfold eta
  linarith

theorem err_le_zeta (j : ℕ) : err j ≤ 2 * zeta j := by
  have h : err j ≤ zeta j := by
    unfold err zeta
    refine div_le_div_of_nonneg_left (by unfold eps; positivity) (by positivity) ?_
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  exact h.trans (le_mul_of_one_le_left (by unfold zeta eps; positivity) (by norm_num))

/-- Errors at a higher digit are small compared with a nearby reserved block. -/
theorem Window.near_scale {G : PhysicalGraph} {n j i k : ℕ} {T : Trace G n}
    (w : Window T j i k) {g t : ℕ} (hg : i ≤ g) (hgt : g ≤ t) (ht : t ≤ k)
    (hd : t ≤ g + 16384) : 2 * zeta j * T.M t ≤ eta j * T.M g := by
  have hi : 1 ≤ i := Nat.one_le_two_pow.trans w.hi
  have hq := T.q_mono (hi.trans hg) hgt (ht.trans w.hf.le)
  unfold Trace.q at hq
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hq
  have hm : (T.M t : ℝ) ≤ T.M g * 2 ^ (t-g) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2 ^ g)
    rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hgt]
  have he : 0 ≤ eps j := by unfold eps; positivity
  have hs : 2 * zeta j * 2 ^ (t-g) ≤ eta j := by
    unfold zeta eta
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    calc
      _ = eps j * (200 * 2 ^ (t-g)) := by ring
      _ ≤ eps j * (2 ^ 8 * 2 ^ (t-g)) := by gcongr; norm_num
      _ ≤ _ := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) he
  calc
    _ ≤ 2 * zeta j * (T.M g * 2 ^ (t-g)) :=
      mul_le_mul_of_nonneg_left hm (by unfold zeta; positivity)
    _ = 2 * zeta j * 2 ^ (t-g) * T.M g := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

end GapScale

section Gap
open Finset

variable {G : PhysicalGraph} {n j i k : ℕ} {T : Trace G n}

private lemma cap {α : Type} [DecidableEq α] {X Y A B D : Finset α}
    (ha : A ⊆ X \ Y) (hd : Disjoint A B)
    (hsub : A ∪ B ⊆ D) (hbad : Y \ X ⊆ D) (hb : Disjoint B (Y \ X)) :
    2 * A.card + B.card + Y.card ≤ D.card + X.card := by
  have h := card_le_card (union_subset hsub hbad)
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_sdiff_sdiff.mono_left ha, hb⟩), card_union_of_disjoint hd] at h
  have h' := card_sdiff_add_card Y X
  rw [union_comm, ← card_sdiff_add_card] at h'
  have := card_le_card ha
  omega

/-- The higher block gives a gain on every edge of A. A fixed block B
prevents a loss on its edges, whichever of the two words is larger. -/
private lemma lead {t : ℕ} (hit : i ≤ t) {A B : Finset G.Edge}
    (ha : A ⊆ T.P t) (hb : B ⊆ T.H t \ T.H i)
    {x y : G.Word} (hxy : ∀ e, e ∉ T.H (t+1) → x e = y e)
    (hd : ∀ e ∈ A, x e ≠ 0 ∧ y e = 0)
    (hc : ∀ e ∈ B, x e ≠ 0 ∨ y e = 0) :
    2 * A.card + B.card + outside G (T.H i) y + T.M i ≤
      T.M (t+1) + outside G (T.H i) x := by
  let X := G.edgeSupport x \ T.H i
  let Y := G.edgeSupport y \ T.H i
  let D := T.H (t+1) \ T.H i
  have h : 2 * A.card + B.card + Y.card ≤ D.card + X.card := by
    apply cap
    · intro e he
      have hni := mt (@T.mono i t hit e) (mem_sdiff.mp (ha he)).2
      simp [X, Y, PhysicalGraph.edgeSupport, hni, (hd e he).1, (hd e he).2]
    · exact disjoint_left.mpr fun _ e f => (mem_sdiff.mp (ha e)).2 (mem_sdiff.mp (hb f)).1
    · apply union_subset
      · intro e he
        have p := mem_sdiff.mp (ha he)
        exact mem_sdiff.mpr ⟨p.1, mt (@T.mono i t hit e) p.2⟩
      · exact hb.trans (sdiff_subset_sdiff (T.mono (Nat.le_succ t)) (Subset.refl _))
    · intro e he
      simp [X, Y, PhysicalGraph.edgeSupport] at he
      refine mem_sdiff.mpr ⟨?_, he.1.2⟩
      by_contra hn
      simp [hxy e hn, he.1.1, he.1.2] at he
    · apply disjoint_left.mpr
      intro e he hbad
      simp [X, Y, PhysicalGraph.edgeSupport, (mem_sdiff.mp (hb he)).2] at hbad
      exact (hc e he).elim (fun h => h hbad.2) (fun h => hbad.1 h)
  have hD : D.card + (T.H i).card = (T.H (t+1)).card :=
    card_sdiff_add_card_eq_card (T.mono (hit.trans (Nat.le_succ _)))
  change 2 * A.card + B.card + Y.card + T.M i ≤ T.M (t+1) + X.card
  unfold Trace.M
  omega

variable {b : ℕ → G.Edge} {x : G.Word}

/-- The same reserved digit argument handles the last block and all carries. -/
private lemma Window.reserve (w : Window T j i k) (hb : Blocks T j i k b)
    (hx : x ∈ T.Z k) (h : Allowed i k b x) {t : ℕ} (hit : i + 16384 ≤ t)
    (ht : t ≤ k) (v : F₂) :
    ∃ B ⊆ T.H t \ T.H i, 2 * zeta j * T.M t ≤ (B.card : ℝ) ∧ ∀ e ∈ B, x e = v := by
  obtain ⟨g, hg, hgt, hv⟩ := h t hit ht v
  have hig : i ≤ g := by omega
  obtain ⟨_, B, hB, hsize, heq⟩ := hb g hig (hgt.trans_le ht)
  refine ⟨B, hB.trans (sdiff_subset_sdiff (T.mono hgt) (T.mono hig)), ?_,
    fun e he => (heq x hx e he).trans hv⟩
  exact (w.near_scale hig hgt.le ht (by omega)).trans
    ((mul_le_mul_of_nonneg_right (eta_le_zeta j) (Nat.cast_nonneg _)).trans hsize)

/-- The last step covers the full interval of the permitted word. Every
other word starts at least the stated distance away. -/
theorem Window.gap (w : Window T j i k) {b : ℕ → G.Edge} (hb : Blocks T j i k b)
    {x : G.Word} (hx : x ∈ T.Z k) (h : Allowed i k b x) :
    outside G (T.H i) x + T.M i ≤ (T.P k).card ∧
    ∀ y ∈ T.Z k, y - x ∉ T.Z i →
      (1 - eta j) * T.M i ≤ |(outside G (T.H i) y : ℝ) - outside G (T.H i) x| := by
  have hi : 1 ≤ i := Nat.one_le_two_pow.trans w.hi
  have hik : i + 16384 ≤ k := by rw [w.hk]; omega
  constructor
  · obtain ⟨B, hB, hsize, hz⟩ := w.reserve hb hx h hik le_rfl 0
    let X := G.edgeSupport x \ T.H i
    have hsub : X ⊆ T.H k \ T.H i := by
      apply sdiff_subset_sdiff _ (Subset.refl _)
      intro e he
      exact of_not_not fun he' => (mem_filter.mp he).2 (hx.2 e he')
    have hd : Disjoint X B :=
      disjoint_left.mpr fun e he he' => (mem_filter.mp (mem_sdiff.mp he).1).2 (hz e he')
    have hc := card_le_card (union_subset hsub hB)
    rw [card_union_of_disjoint hd] at hc
    have hm : outside G (T.H i) x + B.card + T.M i ≤ T.M k := by
      change X.card + B.card + T.M i ≤ T.M k
      unfold Trace.M
      have := card_sdiff_add_card_eq_card (T.mono (show i ≤ k by omega))
      omega
    have hp := w.near k (by omega) le_rfl
    rw [Nat.sub_self, pow_zero, mul_one] at hp
    have he := (mul_le_mul_of_nonneg_right (err_le_zeta j)
      (Nat.cast_nonneg (T.M k))).trans hsize
    have hc' : T.M k ≤ (T.P k).card + B.card := by
      exact_mod_cast (show (T.M k : ℝ) ≤ (T.P k).card + (B.card : ℝ) by linarith only [hp, he])
    omega
  intro y hy hxy
  obtain ⟨t, hit, htk, hne, heq⟩ := w.highest hb hx hy hxy
  obtain ⟨_, A, hA, ha, hbit⟩ := hb t hit htk
  have hbonus : ∃ B ⊆ T.H t \ T.H i,
      2 * zeta j * T.M t ≤ eta j * T.M i + (B.card : ℝ) ∧
      ∀ e ∈ B, x e = x (b t) := by
    by_cases ht : i + 16384 ≤ t
    · obtain ⟨B, hB, hs, hz⟩ := w.reserve hb hx h ht htk.le (x (b t))
      exact ⟨B, hB, hs.trans (le_add_of_nonneg_left (by unfold eta eps; positivity)), hz⟩
    exact ⟨∅, empty_subset _, by simpa using w.near_scale (le_refl i) hit htk.le (by omega),
      by simp⟩
  obtain ⟨B, hB, hs, hz⟩ := hbonus
  have he (e : G.Edge) (h' : e ∉ T.H (t+1)) : y e = x e := sub_eq_zero.mp (heq.2 e h')
  have h2 := T.double (hi.trans hit) (htk.trans w.hf)
  have hlead {u v : ℕ} (hle : 2 * A.card + B.card + u + T.M i ≤ T.M (t+1) + v) :
      (1 - eta j) * T.M i ≤ |(v : ℝ) - u| := by
    have hc : 2 * (A.card : ℝ) + B.card + u + T.M i ≤ 2 * (T.M t : ℝ) + v := by
      exact_mod_cast hle.trans (Nat.add_le_add_right h2 _)
    linarith only [ha, hs, hc, le_abs_self ((v : ℝ) - u)]
  rcases eq_or_ne (x (b t)) 0 with h0 | h0
  · have hy' : y (b t) ≠ 0 := fun h' => hne (h0.trans h'.symm)
    exact hlead (lead hit hA hB he
      (fun e he => ⟨by rw [hbit y hy e he]; exact hy', (hbit x hx e he).trans h0⟩)
      (fun e he => Or.inr ((hz e he).trans h0)))
  · have bin (a : F₂) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hy' : y (b t) = 0 :=
      (bin _).resolve_right fun he' => hne (((bin _).resolve_left h0).trans he'.symm)
    rw [abs_sub_comm]
    exact hlead (lead hit hA hB (fun e he' => (he e he').symm)
      (fun e he => ⟨by rw [hbit x hx e he]; exact h0, (hbit y hy e he).trans hy'⟩)
      (fun e he => Or.inl (by rw [hz e he]; exact h0)))

end Gap

section MajorityArithmetic

/-- The density gain absorbs both the discarded lengths and the one length
allowed to each useless refinement. -/
theorem Window.majority_arithmetic {G : PhysicalGraph} {n j i k : ℕ} {T : Trace G n}
    (w : Window T j i k) {t : ℕ} (hit : i ≤ t) (ht : t ≤ k) {m u : ℕ}
    (hlen : (1 - 2 * eta j) * T.M t - 3 ≤ (m : ℝ))
    (hcount : m * 2 ^ threshold j ≤ 2 ^ t + u * T.M (threshold j)) :
    (1/2 + eps j / 2) * (2 : ℝ) ^ t < (u : ℝ) := by
  have hat := w.ha.trans hit
  have hpow : (2 : ℝ) ^ threshold j ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) hat
  have hlarge : 16 ≤ eps j * T.M (threshold j) := by
    rw [eps, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm,
      show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    have hr := rank_le_card G (T.H (threshold j))
    rw [w.rank _ le_rfl (hat.trans ht)] at hr
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : j + 3 + 4 ≤ 20020 + j)).trans (w.big.trans (hr.trans (Nat.le_succ _)))
  have he : 0 < eps j := by unfold eps; positivity
  have he' : eps j ≤ 1 := by
    rw [eps, div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have hgain : 1/2 + eps j / 2 + eps j / 4 ≤ (1 - 2 * eta j) * (1/2 + eps j) := by
    unfold eta
    nlinarith only [he, mul_le_mul_of_nonneg_left he' he.le]
  have hr := w.ratio t hat ht
  rw [Trace.q, Trace.q, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)] at hr
  have hcount' : (m : ℝ) * 2 ^ threshold j ≤ 2 ^ t + (u : ℝ) * T.M (threshold j) := by
    exact_mod_cast hcount
  by_contra! h
  linarith only [hcount', hpow,
    mul_lt_mul_of_pos_left hr (show 0 < 1 - 2 * eta j by unfold eta; linarith),
    mul_le_mul_of_nonneg_right hgain (show 0 ≤ (T.M (threshold j) : ℝ) * 2 ^ t by positivity),
    mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (2 : ℝ) ^ t by positivity),
    mul_le_mul_of_nonneg_right hlen (show 0 ≤ (2 : ℝ) ^ threshold j by positivity),
    mul_le_mul_of_nonneg_right h (show 0 ≤ (T.M (threshold j) : ℝ) by positivity)]

end MajorityArithmetic

section Majority

variable {G : PhysicalGraph}

/-- Encode a length and a completion by the translated word and the
number of selected edges inside E. A positive count requires usefulness. -/
private theorem refinement_count (E : Finset G.Edge) (U : Submodule F₂ G.Word) (x : G.Word)
    (hU : space G E ≤ U) :
    Nat.card {m : ℕ // ∃ C : G.CycleWord, G.wordLength C.val = m ∧ C.val - x ∈ U} *
      Nat.card (space G E) ≤ Nat.card U +
        Nat.card {z : U // useful G E (x + z.val)} * (E.card + 1) := by
  classical
  let L := {m : ℕ // ∃ C : G.CycleWord, G.wordLength C.val = m ∧ C.val - x ∈ U}
  choose C hl hc using fun m : L => m.property
  let D := L × space G E
  let A := {z : U // useful G E (x + z.val)}
  let z (d : D) : U := ⟨(C d.1).val - x + d.2.val, U.add_mem (hc _) (hU d.2.property)⟩
  let r (d : D) := G.edgeSupport (C d.1).val ∩ E
  have agree (d : D) (e : G.Edge) (he : e ∉ E) : (C d.1).val e = (x + (z d).val) e := by
    simp [z, d.2.property.2 e he]
  have len (d : D) : outside G E (x + (z d).val) + (r d).card = d.1.val := by
    have h : G.edgeSupport (x + (z d).val) \ E = G.edgeSupport (C d.1).val \ E := by
      ext e
      by_cases he : e ∈ E
      · simp [he]
      · simp [PhysicalGraph.edgeSupport, he, agree d e he]
    rw [outside, h, Finset.card_sdiff_add_card_inter]
    exact hl _
  have hu (d : D) (h : (r d).card ≠ 0) : useful G E (x + (z d).val) := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨hs, hE⟩ := Finset.mem_inter.mp he
    exact ⟨C d.1, ⟨e, hE, (Finset.mem_filter.mp hs).2⟩, agree d⟩
  let f (d : D) : U ⊕ (A × Fin (E.card + 1)) :=
    if h : (r d).card = 0 then .inl (z d)
    else .inr (⟨z d, hu d h⟩, ⟨(r d).card,
      Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)⟩)
  have inj : Function.Injective f := by
    intro d d' h
    have hz : z d = z d' ∧ (r d).card = (r d').card := by
      unfold f at h
      split_ifs at h with h₁ h₂ h₂
      · exact ⟨Sum.inl.inj h, h₁.trans h₂.symm⟩
      · have hp := Sum.inr.inj h
        exact ⟨congrArg (fun a : A × Fin (E.card + 1) => a.1.val) hp,
          congrArg (fun a : A × Fin (E.card + 1) => a.2.val) hp⟩
    have he : d.1 = d'.1 := Subtype.ext (by rw [← len d, ← len d', hz.1, hz.2])
    apply Prod.ext he
    apply Subtype.ext
    have hval := congrArg Subtype.val hz.1
    dsimp [z] at hval
    rw [he] at hval
    exact add_left_cancel hval
  have hfin : Nat.card (Fin (E.card+1)) = E.card+1 := Nat.card_eq_of_equiv_fin (Equiv.refl _)
  simpa only [D, Nat.card_prod, Nat.card_sum, hfin] using Nat.card_le_card_of_injective f inj

/-- This applies both to one permitted word and, taking t = k, to the whole space. -/
theorem Window.majority {n j i k : ℕ} {T : Trace G n} (w : Window T j i k)
    {t : ℕ} (hit : i ≤ t) (ht : t ≤ k) (x : G.Word)
    (len : (1 - 2 * eta j) * T.M t - 3 ≤
      (Nat.card {m : ℕ // ∃ C : G.CycleWord, G.wordLength C.val = m ∧ C.val - x ∈ T.Z t} : ℝ)) :
    Majority G (T.H (threshold j)) (T.Z t) x j := by
  have hat := w.ha.trans hit
  have h := refinement_count (T.H (threshold j)) (T.Z t) x (space_mono G (T.mono hat))
  rw [space_card, w.rank _ le_rfl (hat.trans ht), w.card hat ht] at h
  unfold Majority
  rw [w.card hat ht, Nat.cast_pow, Nat.cast_ofNat]
  exact w.majority_arithmetic hit ht len h

/-- Any interval of realized lengths contributes its full cardinality. -/
lemma lengths_card {U : Submodule F₂ G.Word} {x : G.Word} (L : Finset ℕ)
    (h : ∀ m ∈ L, ∃ C : G.CycleWord, G.wordLength C.val = m ∧ C.val - x ∈ U) :
    L.card ≤ Nat.card {m : ℕ // ∃ C : G.CycleWord, G.wordLength C.val = m ∧ C.val - x ∈ U} := by
  let A := {m : ℕ // ∃ C : G.CycleWord, G.wordLength C.val = m ∧ C.val - x ∈ U}
  have hbound (m : A) : m.val < G.edgeCount + 1 := by
    obtain ⟨C, he, _⟩ := m.property
    exact Nat.lt_succ_of_le (he ▸ G.wordLength_le C.val)
  letI : Finite A := Finite.of_injective (fun m : A => (⟨m.val, hbound m⟩ : Fin (G.edgeCount+1)))
    (fun _ _ he => Subtype.ext (congrArg Fin.val he))
  rw [← Fintype.card_coe L, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun m : L => (⟨m.val, h _ m.property⟩ : A))
    (fun _ _ he => Subtype.ext (congrArg (fun m : A => m.val) he))

theorem Window.global_majority {n j i k : ℕ} {T : Trace G n} (w : Window T j i k) :
    Majority G (T.H (threshold j)) (T.Z k) 0 j := by
  have hik : i ≤ k := by rw [w.hk]; omega
  apply w.majority hik le_rfl 0
  have h : (1 - 2 * eta j) * T.M k ≤ ((T.P k).card : ℝ) := by
    have he : err j ≤ eta j := by
      unfold err eta
      refine div_le_div_of_nonneg_left (by unfold eps; positivity) (by norm_num) ?_
      exact le_trans (show (100:ℝ) ≤ 2 ^ 7 by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide))
    have hn := w.near k hik le_rfl
    rw [Nat.sub_self, pow_zero, mul_one] at hn
    exact (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ eta j by unfold eta eps; positivity] :
      1 - 2 * eta j ≤ 1 - err j) (Nat.cast_nonneg _)).trans hn
  refine le_trans ?_ (Nat.cast_le.mpr (lengths_card (G := G) (x := 0) (U := T.Z k)
    (Finset.Ico 3 (T.P k).card) ?_))
  · rw [Nat.card_Ico]
    have hc : (T.P k).card ≤ (T.P k).card - 3 + 3 := by omega
    have hc' : ((T.P k).card : ℝ) ≤ ((T.P k).card - 3 : ℕ) + (3 : ℝ) := by exact_mod_cast hc
    linarith
  · intro m hm
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hm
    obtain ⟨C, hc, hsub⟩ := w.prefix m hl (by omega)
    refine ⟨C, hc, ?_⟩
    rw [sub_zero]
    exact ⟨C.property.2.1, fun e he => by
      by_contra hn
      exact he (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))⟩

end Majority

section Local
open Finset

/-- The interior of the interval belongs to just one word. Discard its
first three positions as well, so all remaining lengths must occur. -/
theorem Window.local_majority {G : PhysicalGraph} {n j i k : ℕ} {T : Trace G n}
    (w : Window T j i k) {b : ℕ → G.Edge} (hb : Blocks T j i k b)
    {x : G.Word} (hx : x ∈ T.Z k) (h : Allowed i k b x) :
    Majority G (T.H (threshold j)) (T.Z i) x j := by
  let S := outside G (T.H i) x
  let r := ⌊eta j * T.M i⌋₊
  let L := Ico (S + r + 3) (S + T.M i - r)
  obtain ⟨hend, hgap⟩ := w.gap hb hx h
  apply w.majority le_rfl (by rw [w.hk]; omega) x
  refine le_trans ?_ (Nat.cast_le.mpr (lengths_card (G := G) (x := x) (U := T.Z i) L ?_))
  · have hc : T.M i ≤ L.card + 2 * r + 3 := by
      unfold L
      rw [Nat.card_Ico]
      omega
    have hc' : (T.M i : ℝ) ≤ L.card + 2 * (r : ℝ) + 3 := by exact_mod_cast hc
    have hr : (r : ℝ) ≤ eta j * T.M i := Nat.floor_le (by unfold eta eps; positivity)
    linarith only [hc', hr]
  intro m hm
  obtain ⟨hl, hu⟩ := mem_Ico.mp hm
  change S + T.M i ≤ _ at hend
  obtain ⟨C, hc, hsub⟩ := w.prefix m (by omega) (by omega)
  refine ⟨C, hc, ?_⟩
  by_contra hn
  have hy : C.val ∈ T.Z k := by
    refine ⟨C.property.2.1, fun e he => ?_⟩
    exact of_not_not fun hne => he (hsub (mem_filter.mpr ⟨mem_univ _, hne⟩))
  apply not_lt_of_ge (hgap _ hy hn)
  let Y := outside G (T.H i) C.val
  have hm' : Y ≤ m ∧ m < Y + T.M i := by
    have hlen : Y + (G.edgeSupport C.val ∩ T.H i).card = m :=
      (card_sdiff_add_card_inter (G.edgeSupport C.val) (T.H i)).trans hc
    have hm : (G.edgeSupport C.val ∩ T.H i).card ≤ (T.H i).card :=
      card_le_card inter_subset_right
    unfold Trace.M
    omega
  have h₁ : (Y : ℝ) + r + 1 ≤ S + (T.M i : ℝ) := by
    exact_mod_cast (show Y + r + 1 ≤ S + T.M i by omega)
  have h₂ : (S : ℝ) + r + 1 ≤ Y + (T.M i : ℝ) := by
    exact_mod_cast (show S + r + 1 ≤ Y + T.M i by omega)
  have hr : eta j * T.M i < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  change |(Y : ℝ) - S| < _
  exact abs_lt.mpr ⟨by linarith only [h₂, hr], by linarith only [h₁, hr]⟩

end Local

end Erdos1016.Direct
