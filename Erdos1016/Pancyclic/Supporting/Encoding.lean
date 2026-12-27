module

public import Erdos1016.Pancyclic.Supporting.Recurrence

@[expose] public section

/-! # Equal edge indicators and prescribed digits -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

section Space

/-- Restriction and extension by zero identify the two models of the cycle space. -/
def spaceEquiv (G : PhysicalGraph) (E : Finset G.Edge) :
    space G E ≃ₗ[F₂] G.RestrictedCycleSpace E where
  toFun x := ⟨G.restrictWord E x.1, by
    change G.boundary (G.extendWord E (G.restrictWord E x.1)) = 0
    rw [G.extend_restrict_of_outside_zero E x.1 x.2.2]
    exact x.2.1⟩
  invFun x := ⟨G.extendWord E x.1, ⟨x.2,
    fun e he => by simp [PhysicalGraph.extendWord, he]⟩⟩
  left_inv x := Subtype.ext (G.extend_restrict_of_outside_zero E x.1 x.2.2)
  right_inv x := Subtype.ext (G.restrict_extendWord E x.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem space_card (G : PhysicalGraph) (E : Finset G.Edge) :
    Nat.card (space G E) = 2 ^ G.restrictedCycleRank E := by
  classical
  rw [Nat.card_congr (spaceEquiv G E).toEquiv, Nat.card_eq_fintype_card]
  simpa [F₂, PhysicalGraph.restrictedCycleRank] using
    (Module.card_eq_pow_finrank (K := F₂) (V := G.RestrictedCycleSpace E))

theorem rank_le_card (G : PhysicalGraph) (E : Finset G.Edge) :
    G.restrictedCycleRank E ≤ E.card := by
  simpa [PhysicalGraph.restrictedCycleRank, PhysicalGraph.RestrictedWord, PhysicalGraph.RestrictedEdge] using
    (G.RestrictedCycleSpace E).finrank_le

theorem space_mono (G : PhysicalGraph) {E F : Finset G.Edge} (h : E ⊆ F) :
    space G E ≤ space G F :=
  fun _ hx => ⟨hx.1, fun e he => hx.2 e (mt (@h e) he)⟩

variable {G : PhysicalGraph} {n j i k : ℕ} {T : Trace G n}

theorem Window.card (w : Window T j i k) {t : ℕ} (ha : threshold j ≤ t) (ht : t ≤ k) :
    Nat.card (T.Z t) = 2 ^ t := by
  rw [Trace.Z, space_card, w.rank t ha ht]

theorem Window.prefix (w : Window T j i k) :
    ShortProof.SupportedPrefix G (T.H k) ((T.P k).card - 1) := by
  rcases T.step k w.hf with ⟨hlt, _⟩ | ⟨_, C, hC, hp⟩
  · exact ((w.rank k (w.ha.trans (by rw [w.hk]; omega)) le_rfl).not_gt hlt).elim
  have h : T.P k ⊆ G.edgeSupport C.1 := by
    rw [Trace.P, hC]
    intro e he
    exact (Finset.mem_union.mp (Finset.mem_sdiff.mp he).1).resolve_left (Finset.mem_sdiff.mp he).2
  exact fun ℓ hℓ hle => hp ℓ hℓ (hle.trans (Nat.sub_le_sub_right (Finset.card_le_card h) _))

end Space

section Toggle

variable {G : PhysicalGraph} {n j i k : ℕ} {T : Trace G n}

/-- The cycle added at rank t flips every edge in the new piece. -/
theorem Window.toggle (w : Window T j i k) {t : ℕ} (hi : i ≤ t) (ht : t < k) :
    ∃ c ∈ T.Z (t+1), ∀ e ∈ T.P t, c e ≠ 0 := by
  rcases T.step t (ht.trans w.hf) with ⟨hlt, _⟩ | ⟨_, C, hC, _⟩
  · exact ((w.rank t (w.ha.trans hi) ht.le).not_gt hlt).elim
  refine ⟨C.val, ⟨C.property.2.1, ?_⟩, ?_⟩
  · intro e he
    by_contra h
    exact he (by rw [hC]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · intro e he
    rw [Trace.P, hC] at he
    obtain ⟨he, hne⟩ := Finset.mem_sdiff.mp he
    exact (Finset.mem_filter.mp ((Finset.mem_union.mp he).resolve_left hne)).2

/-- Setting one new bit to zero recovers the preceding space by codimension one. -/
theorem Window.descend (w : Window T j i k) {t : ℕ} (hi : i ≤ t) (ht : t < k)
    {x : G.Word} (hx : x ∈ T.Z (t+1)) {e : G.Edge} (he : e ∈ T.P t)
    (hz : x e = 0) : x ∈ T.Z t := by
  obtain ⟨c, hc, hce⟩ := w.toggle hi ht
  let V := T.Z (t+1) ⊓ LinearMap.ker (LinearMap.proj e : G.Word →ₗ[F₂] F₂)
  have hsub : T.Z t ≤ V := fun y hy =>
    ⟨space_mono G (T.mono (Nat.le_succ t)) hy, hy.2 e (Finset.mem_sdiff.mp he).2⟩
  have hlt : V < T.Z (t+1) :=
    lt_of_le_not_ge inf_le_left fun h => hce e he (h hc).2
  have heq : T.Z t = V := by
    refine Submodule.eq_of_le_of_finrank_le hsub ?_
    have h := Submodule.finrank_lt_finrank_of_lt hlt
    rw [(spaceEquiv G (T.H (t+1))).finrank_eq] at h
    rw [(spaceEquiv G (T.H t)).finrank_eq]
    change Module.finrank F₂ V < G.restrictedCycleRank (T.H (t+1)) at h
    change Module.finrank F₂ V ≤ G.restrictedCycleRank (T.H t)
    rw [w.rank _ (w.ha.trans hi) ht.le]
    rw [w.rank _ (w.ha.trans hi |>.trans (Nat.le_succ t)) ht] at h
    exact Nat.le_of_lt_succ h
  exact heq.symm ▸ (show x ∈ V from ⟨hx, hz⟩)

end Toggle

section Blocks
open Finset

/-- Number of zeros minus number of ones on the new edges. -/
private def bias (G : PhysicalGraph) (P : Finset G.Edge) (x : G.Word) : ℝ :=
  ∑ e ∈ P, if x e = 0 then (1 : ℝ) else -1

private def signBit (a : F₂) : ℝ := if a = 0 then 1 else -1

private lemma bit_cases (a : F₂) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma flip (a b c d : F₂) (h : a ≠ b) :
    signBit (a + c) * signBit (b + d) = -(signBit c * signBit d) := by
  have htwo : (1 : F₂) + 1 = 0 := by decide
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> rcases bit_cases d with rfl | rfl <;>
    simp [signBit, htwo] at *

private lemma pairSum (G : PhysicalGraph) (U : Submodule F₂ G.Word) [Fintype U]
    (e f : G.Edge) :
    ∑ x : U, signBit (x.val e) * signBit (x.val f) =
      if ∀ x : U, x.val f = x.val e then (Nat.card U : ℝ) else 0 := by
  split_ifs with h
  · have he (x : U) : signBit (x.val e) * signBit (x.val f) = 1 := by
      rw [h x]; unfold signBit; split <;> norm_num
    simp [he, Nat.card_eq_fintype_card]
  · push Not at h
    obtain ⟨y, hy⟩ := h
    have ht := Equiv.sum_comp (Equiv.addLeft y) (fun x : U => signBit (x.val e) * signBit (x.val f))
    change ∑ x : U, signBit (y.val e + x.val e) * signBit (y.val f + x.val f) = _ at ht
    have hflip (x : U) :
        signBit (y.val e + x.val e) * signBit (y.val f + x.val f) =
          -(signBit (x.val e) * signBit (x.val f)) := flip _ _ _ _ hy.symm
    simp_rw [hflip, sum_neg_distrib] at ht
    linarith

/-- A large mean absolute bias forces a large block of equal coordinate maps. -/
private theorem moment (G : PhysicalGraph) (P : Finset G.Edge) (U : Submodule F₂ G.Word)
    [Fintype U] (hP : P.Nonempty) (m z : ℝ) (hm : (P.card : ℝ) ≤ m)
    (hb : (1 - z) * m * (Nat.card U : ℝ) ≤ ∑ x : U, |bias G P x.val|) :
    ∃ b ∈ P, ∃ A : Finset G.Edge, A ⊆ P ∧ (1 - 2*z) * m ≤ (A.card : ℝ) ∧
      ∀ x ∈ U, ∀ e ∈ A, x e = x b := by
  let A (e : G.Edge) := P.filter fun f => ∀ x : U, x.val f = x.val e
  obtain ⟨b, hp, hmax⟩ := P.exists_max_image (fun e => (A e).card) hP
  refine ⟨b, hp, A b, filter_subset _ _, ?_, fun x hx e he => (mem_filter.mp he).2 ⟨x,hx⟩⟩
  have hu : (∑ x : U, bias G P x.val ^ 2) ≤ m * ((A b).card * (Nat.card U : ℝ)) := by
    calc
      _ = ∑ x : U, ∑ e ∈ P, ∑ f ∈ P, signBit (x.val e) * signBit (x.val f) := by
        simp_rw [bias, pow_two, sum_mul, mul_sum]
        rfl
      _ = ∑ e ∈ P, (A e).card * (Nat.card U : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        rw [sum_comm]
        simp_rw [pairSum, ← sum_filter, sum_const, nsmul_eq_mul]
        rfl
      _ ≤ ∑ _e ∈ P, (A b).card * (Nat.card U : ℝ) := by
        refine sum_le_sum fun e he => ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmax e he) (by positivity)
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
  have hl : (∑ x : U, (2 * m * |bias G P x.val| - m^2)) ≤ ∑ x : U, bias G P x.val ^ 2 := by
    refine sum_le_sum fun x _ => ?_
    nlinarith only [sq_nonneg (|bias G P x.val| - m), sq_abs (bias G P x.val)]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hl
  have hm' : 0 < m := lt_of_lt_of_le (by exact_mod_cast hP.card_pos) hm
  apply le_of_mul_le_mul_right _ (mul_pos hm' (show (0 : ℝ) < Nat.card U by exact_mod_cast Nat.card_pos))
  nlinarith only [hl, hu, mul_le_mul_of_nonneg_left hb hm'.le]

/-- The common hull of the two size intervals exchanged by a toggle on P. -/
private def sizes (G : PhysicalGraph) (E P : Finset G.Edge) (x : G.Word) : Finset ℕ :=
  let a := (G.edgeSupport x \ (E ∪ P)).card
  let b := (P ∩ G.edgeSupport x).card
  let c := (P \ G.edgeSupport x).card
  Icc (a + min b c) (a + max b c + E.card)

private theorem sizes_card (G : PhysicalGraph) (E P : Finset G.Edge) (x : G.Word) :
    ((sizes G E P x).card : ℝ) ≤ (E.card : ℝ) + 1 + |bias G P x| := by
  have hb : bias G P x = ((P \ G.edgeSupport x).card : ℝ) - (P ∩ G.edgeSupport x).card := by
    rw [bias, sum_ite, sdiff_eq_filter, ← filter_mem_eq_inter]
    simp [PhysicalGraph.edgeSupport, sub_eq_add_neg]
  simp only [hb, sizes, Nat.card_Icc]
  rw [Nat.cast_sub (by omega)]
  push_cast
  rw [← max_sub_min_eq_abs]
  exact le_of_eq (by ring)

private theorem sizes_mem (G : PhysicalGraph) (E P : Finset G.Edge) (h : Disjoint E P)
    (c x : G.Word) (ho : ∀ e, e ∉ E ∪ P → x e = c e)
    (ht : (∀ e ∈ P, x e = c e) ∨ (∀ e ∈ P, x e ≠ c e)) :
    G.wordLength c ∈ sizes G E P x := by
  have he : G.edgeSupport x \ (E ∪ P) = G.edgeSupport c \ (E ∪ P) := by
    ext e
    by_cases h' : e ∈ E ∪ P
    · simp [h']
    · simp [PhysicalGraph.edgeSupport, h', ho e h']
  have hd : (G.edgeSupport c \ (E ∪ P)).card + (P ∩ G.edgeSupport c).card +
      (E ∩ G.edgeSupport c).card = G.wordLength c := by
    rw [add_assoc, Nat.add_comm (P ∩ G.edgeSupport c).card,
      ← card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left h),
      ← union_inter_distrib_right, inter_comm, card_sdiff_add_card_inter]
    rfl
  have hm : (E ∩ G.edgeSupport c).card ≤ E.card := card_le_card inter_subset_left
  simp only [sizes, mem_Icc, he]
  rcases ht with ht | ht
  · have hP : P ∩ G.edgeSupport x = P ∩ G.edgeSupport c := by
      ext e
      by_cases h' : e ∈ P <;> simp [h', PhysicalGraph.edgeSupport, ht]
    rw [hP]
    omega
  · have hP : P \ G.edgeSupport x = P ∩ G.edgeSupport c := by
      ext e
      by_cases h' : e ∈ P
      · have hne := ht e h'
        simp [PhysicalGraph.edgeSupport, h']
        generalize x e = a, c e = b at hne ⊢
        rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
          simp_all
      · simp [h']
    rw [hP]
    omega

variable {G : PhysicalGraph} {n j i k t : ℕ} {T : Trace G n}

private theorem Window.p_nonempty (w : Window T j i k) (hi : i ≤ t) (ht : t < k) :
    (T.P t).Nonempty := by
  have ha := w.ha.trans hi
  apply ne_empty_iff_nonempty.mp
  intro h
  have he := Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) (T.mono (Nat.le_succ t))
  have hr := w.rank (t+1) (by omega) ht
  rw [he, w.rank t ha ht.le] at hr
  omega

/-- Double count incidences between lengths and paired intervals. -/
private lemma count_sizes {α : Type} [Fintype α] (F : α → Finset ℕ) (S : Finset ℕ) (r : ℕ)
    (h : ∀ l ∈ S, r ≤ (univ.filter (fun x => l ∈ F x)).card) :
    S.card * r ≤ ∑ x, (F x).card := by
  calc
    _ = ∑ _ ∈ S, r := by simp
    _ ≤ ∑ l ∈ S, (univ.filter (fun x => l ∈ F x)).card := sum_le_sum h
    _ = ∑ x, (S.filter fun l => l ∈ F x).card := by
      simp_rw [card_filter]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun x _ => card_le_card fun _ hl => (mem_filter.mp hl).2

private theorem Window.error (w : Window T j i k) (hi : i ≤ t) (ht : t < k) :
    (2 * err j * T.M t + 6 ≤ zeta j / 2 * T.M t) := by
  have h1 : 8 * err j ≤ zeta j := by
    have h : (8 : ℝ) * 2 ^ (18000 : ℕ) ≤ 2 ^ (20000 : ℕ) := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    rw [err, zeta, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using
      (mul_le_mul_of_nonneg_right h (show 0 ≤ eps j by unfold eps; positivity))
  have h2 : 32 ≤ zeta j * T.M t := by
    rw [zeta, eps, div_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity),
      show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add]
    have ha := w.ha.trans hi
    have hr := rank_le_card G (T.H t)
    rw [w.rank t ha ht.le] at hr
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 5 + (j + 3 + 18000) ≤ 20020 + j)).trans
        (w.big.trans (ha.trans (hr.trans (Nat.le_succ _))))
  linarith only [h2, mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (T.M t))]

/-- Every translate of a cycle by Z_(t+1) covers the corresponding length. -/
private theorem Window.pairs (w : Window T j i k) (hi : i ≤ t) (ht : t < k)
    [Fintype (T.Z k)] :
    ((T.P k).card - 3) * 2 ^ (t+1) ≤
    ∑ x : T.Z k, (sizes G (T.H t) (T.P t) x.val).card := by
  classical
  rw [← Nat.card_Ico 3 (T.P k).card]
  apply count_sizes (fun x : T.Z k => sizes G (T.H t) (T.P t) x.val)
  intro l hl
  obtain ⟨hl, hu⟩ := mem_Ico.mp hl
  obtain ⟨C, hc, hs⟩ := w.prefix l hl (by omega)
  have hz : C.val ∈ T.Z k :=
    ⟨C.property.2.1, fun e he => by
      by_contra h
      exact he (hs (mem_filter.mpr ⟨mem_univ _, h⟩))⟩
  let f (z : T.Z (t+1)) : T.Z k :=
    ⟨C.val + z.val, add_mem hz (space_mono G (T.mono ht) z.property)⟩
  let := Fintype.ofFinite (T.Z (t+1))
  rw [← w.card ((w.ha.trans hi).trans (Nat.le_succ t)) ht, Nat.card_eq_fintype_card,
      ← card_univ]
  refine card_le_card_of_injOn f ?_ (fun _ _ _ _ h =>
    Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
  intro z _
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← hc]
  apply sizes_mem G _ _ disjoint_sdiff
  · intro e he
    rw [union_sdiff_of_subset (T.mono (Nat.le_succ t))] at he
    exact add_eq_left.mpr (z.property.2 e he)
  · by_cases h : ∃ e ∈ T.P t, z.val e = 0
    · obtain ⟨e, he, h0⟩ := h
      have hzt := w.descend hi ht z.property he h0
      exact Or.inl fun u hu => add_eq_left.mpr (hzt.2 u (mem_sdiff.mp hu).2)
    · exact Or.inr fun e he h' => h ⟨e, he, add_eq_left.mp h'⟩

private theorem Window.bias_sum (w : Window T j i k) (hi : i ≤ t) (ht : t < k)
    [Fintype (T.Z k)] :
    (1 - zeta j / 2) * T.M t * (Nat.card (T.Z k) : ℝ) ≤
    ∑ x : T.Z k, |bias G (T.P t) x.val| := by
  have hpair : (((T.P k).card : ℝ) - 3) * 2 ^ (t+1) ≤
      ∑ x : T.Z k, (((T.H t).card : ℝ) + 1 + |bias G (T.P t) x.val|) := by
    refine le_trans ?_ (sum_le_sum (s := univ) fun x _ => sizes_card G (T.H t) (T.P t) x.val)
    have hsub : ((T.P k).card : ℝ) - 3 ≤ (((T.P k).card - 3 : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show (T.P k).card ≤ (T.P k).card - 3 + 3 by omega)
    apply le_trans (mul_le_mul_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ 2^(t+1)))
    exact_mod_cast w.pairs hi ht
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ← Nat.cast_succ, pow_succ] at hpair
  change _ ≤ (Nat.card (T.Z k) : ℝ) * T.M t + _ at hpair
  rw [w.card ((w.ha.trans hi).trans ht.le) le_rfl, Nat.cast_pow, Nat.cast_ofNat] at hpair ⊢
  have hn := mul_le_mul_of_nonneg_right (w.near _ hi ht.le)
    (show 0 ≤ (2 : ℝ) ^ t by positivity)
  rw [mul_right_comm _ (T.M t : ℝ), mul_assoc (1 - err j), ← pow_add, Nat.sub_add_cancel ht.le] at hn
  have hp : (2 : ℝ) ^ t ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) ht.le
  linarith only [hn, hp, hpair, mul_le_mul_of_nonneg_right (w.error hi ht)
    (show 0 ≤ (2 : ℝ) ^ k by positivity)]

/-- Each step has a block of edges with one common coordinate on the entire larger space. -/
theorem Window.blocks (w : Window T j i k) : ∃ b, Blocks T j i k b := by
  classical
  have hip : 0 < i := lt_of_lt_of_le (by positivity) w.hi
  obtain ⟨e, _⟩ := w.p_nonempty (t := i) le_rfl (by rw [w.hk]; omega)
  let : Nonempty G.Edge := ⟨e⟩
  have aux (t : ℕ) (hi : i ≤ t) (ht : t < k) :
      ∃ b ∈ T.P t, ∃ A : Finset G.Edge, A ⊆ T.P t ∧ (1 - zeta j) * T.M t ≤ (A.card : ℝ) ∧
      ∀ x ∈ T.Z k, ∀ e ∈ A, x e = x b := by
    have hm : (T.P t).card ≤ T.M t := by
      have hd := T.double (hip.trans_le hi) (ht.trans w.hf)
      rw [Trace.P, card_sdiff_of_subset (T.mono (show t ≤ t + 1 by omega))]
      unfold Trace.M at hd ⊢
      omega
    have h := moment G (T.P t) (T.Z k) (w.p_nonempty hi ht)
      (T.M t) (zeta j / 2) (by exact_mod_cast hm) (w.bias_sum hi ht)
    rwa [show 2 * (zeta j / 2) = zeta j by ring] at h
  choose! b hb using aux
  exact ⟨b, hb⟩

end Blocks

section Bits

variable {G : PhysicalGraph} {n j i k : ℕ} {T : Trace G n} {b : ℕ → G.Edge}

/-- The last differing digit determines the last piece that can differ. -/
theorem Window.highest (w : Window T j i k) (hb : Blocks T j i k b)
    {x y : G.Word} (hx : x ∈ T.Z k) (hy : y ∈ T.Z k) (hxy : y - x ∉ T.Z i) :
    ∃ t, i ≤ t ∧ t < k ∧ x (b t) ≠ y (b t) ∧ y - x ∈ T.Z (t+1) := by
  by_contra h
  apply hxy
  refine Nat.decreasingInduction' (motive := fun t => y - x ∈ T.Z t) ?_
    (show i ≤ k by rw [w.hk]; omega) ((T.Z k).sub_mem hy hx)
  intro t ht hi hsucc
  refine w.descend hi ht hsucc (hb t hi ht).1 (sub_eq_zero.mpr ?_)
  exact Eq.symm (by_contra fun hn => h ⟨t, hi, ht, hn, hsucc⟩)

/-- Set the digits in descending order. Each toggle preserves all higher digits. -/
theorem Window.realize (w : Window T j i k) (hb : Blocks T j i k b) (v : ℕ → F₂) :
    ∃ x ∈ T.Z k, ∀ t, i ≤ t → t < k → x (b t) = v t := by
  refine Nat.decreasingInduction' (motive := fun s => ∃ x ∈ T.Z k, ∀ t, s ≤ t → t < k → x (b t) = v t)
    ?_ (show i ≤ k by rw [w.hk]; omega) ⟨0, (T.Z k).zero_mem, fun _ h h' => (not_lt_of_ge h h').elim⟩
  rintro s hs hi ⟨x, hx, hv⟩
  obtain ⟨c, hc, hce⟩ := w.toggle hi hs
  let a := (v s - x (b s)) / c (b s)
  refine ⟨x + a • c, (T.Z k).add_mem hx ((T.Z k).smul_mem a (space_mono G (T.mono hs) hc)), ?_⟩
  intro t hst ht
  change x (b t) + a * c (b t) = v t
  rcases hst.eq_or_lt with hst | hlt
  · subst t
    rw [show a * c (b s) = v s - x (b s) from div_mul_cancel₀ _ (hce _ (hb s hi hs).1)]
    abel
  · have hn := (Finset.mem_sdiff.mp (hb t (hi.trans hlt.le) ht).1).2
    rw [hc.2 _ (mt (@T.mono _ _ hlt _) hn), mul_zero, add_zero, hv t hlt ht]

/-- Prescribe alternating values at multiples of 8192. Every interval of
16384 consecutive digits contains one of each value. -/
theorem Window.prescribe (w : Window T j i k) (hb : Blocks T j i k b) :
    ∃ S ⊆ T.H k \ T.H i, 8192 * S.card ≤ k ∧
      ∃ x ∈ T.Z k, ∀ y : G.Word, (∀ e ∈ S, y e = x e) → Allowed i k b y := by
  let A := (Finset.Ico i k).filter fun t => t % 8192 = 0
  let v : ℕ → F₂ := fun t => if t % 16384 = 0 then 0 else 1
  obtain ⟨x, hx, hv⟩ := w.realize hb v
  refine ⟨A.image b, ?_, ?_, x, hx, ?_⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hi, hk⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp (hb t hi hk).1
    exact Finset.mem_sdiff.mpr ⟨T.mono hk h1, mt (@T.mono _ _ hi _) h2⟩
  · have h : A.card ≤ (Finset.range (k / 8192)).card := by
      refine Finset.card_le_card_of_injOn (fun t => t / 8192) ?_ ?_
      · intro t ht
        have hk := w.hk
        have ht' := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2
        exact Finset.mem_range.mpr (show t / 8192 < k / 8192 by omega)
      · intro t ht s hs he
        change t / 8192 = s / 8192 at he
        have := (Finset.mem_filter.mp ht).2
        have := (Finset.mem_filter.mp hs).2
        omega
    rw [Finset.card_range] at h
    have := Finset.card_image_le (s := A) (f := b)
    omega
  · intro y hy t ht hk a
    have ha : ∃ g, t - 16384 ≤ g ∧ g < t ∧ g % 8192 = 0 ∧ v g = a := by
      rcases bit_cases a with rfl | rfl
      · refine ⟨16384 * ((t - 1) / 16384), by omega, by omega, by omega, ite_eq_left (by omega)⟩
      · refine ⟨16384 * ((t - 8193) / 16384) + 8192, by omega, by omega, by omega, ite_eq_right (by omega)⟩
    obtain ⟨g, hlo, hlt, hg, rfl⟩ := ha
    have hi : i ≤ g := by omega
    have hgt := hlt.trans_le hk
    exact ⟨g, hlo, hlt, (hy _ (Finset.mem_image_of_mem b
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi, hgt⟩, hg⟩))).trans (hv g hi hgt)⟩

end Bits

end Erdos1016.Direct
