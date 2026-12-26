import Erdos1016.Pancyclic.Supporting.Reduction
import Erdos1016.Pancyclic.Supporting.Translate
import Erdos1016.Pancyclic.Supporting.Centers
import Erdos1016.Pancyclic.Supporting.LowRuns
import Erdos1016.Pancyclic.Supporting.Intervals

/-! # A permitted word that contradicts the majority bound -/

set_option autoImplicit false
set_option exponentiation.threshold 1024
noncomputable section
namespace Erdos1016.Direct

section Cutoffs

/-- Packing size and error bound for the translation lemma. -/
def Sufficient (j L b N : ℕ) : Prop :=
  8 * L ≤ N ∧ (1 - 1 / (2 : ℝ) ^ b) ^ (N / (16 * L)) ≤ eps j

private theorem enough_of_budget {j L b N : ℕ} (hL : 0 < L)
    (h : 16 * L * 2 ^ (j + 3) * 2 ^ b ≤ N) : Sufficient j L b N := by
  let d := N / (16 * L)
  let a := 1 / (2 : ℝ) ^ b
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : 0 ≤ 1 - a := sub_nonneg.mpr (div_le_self (by norm_num)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hd : 2 ^ (j + 3) * 2 ^ b ≤ d := by
    unfold d
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 16 * L)]
    rwa [mul_comm, ← mul_assoc]
  constructor
  · have := (show 1 ≤ 2 ^ (j + 3) * 2 ^ b from Nat.mul_pos (by positivity) (by positivity)).trans hd
    have hN := (Nat.le_div_iff_mul_le (by positivity : 0 < 16 * L)).mp this
    omega
  have hb : (2 : ℝ) ^ (j + 3) ≤ (1 + a) ^ d := by
    apply le_trans _ (one_add_mul_le_pow (show -2 ≤ a by linarith) d)
    apply le_add_of_nonneg_of_le zero_le_one
    unfold a
    rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hd
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (j + 3))).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hu d))
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg hu (by positivity)) (by nlinarith only [sq_nonneg a])

private theorem slack {m : ℕ} (hm : 64 ≤ m) : 4800000 * (m * m) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have := Nat.mul_le_mul_right m hm
    rw [pow_succ, Nat.succ_mul m, Nat.mul_succ m m]
    omega

/-- A single logarithmic scale suffices for both uses of the translation lemma. -/
theorem Window.cutoffs {G : PhysicalGraph} {n j i k : ℕ} {T : Trace G n}
    (w : Window T j i k) :
    ∃ m : ℕ, 10000 ≤ m ∧ 2 ^ (100 * m) ≤ k ∧ k < 2 ^ (100 * (m + 1)) ∧
      2 ^ 1024 ≤ k ∧ 10000 * (480 * m * 2 ^ (99 * m)) ≤ k ∧
      (∀ N : ℕ, k ≤ N ^ 2 → Sufficient j 40 40 N) ∧
      Sufficient j (240 * m) (98 * m) (2 ^ (99 * m)) := by
  let m := Nat.log 2 k / 100
  have hr : 2 ^ 20 * 2 ^ (j + 3) ≤ threshold j := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20 + (j + 3) ≤ 20020 + j)).trans w.big
  rw [show (2 : ℕ) ^ 20 = 1048576 by decide] at hr
  have hi : 2 ^ (3 * threshold j) ≤ k := w.hi.trans (by
    rw [w.hk]; exact Nat.le_mul_of_pos_left _ (by positivity))
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hi
  have hp : 0 < 2 ^ (j + 3) := by positivity
  have hm : 10000 ≤ m := by unfold m; omega
  have hj : 2 ^ (j + 3) ≤ m := by unfold m; omega
  have hk : 2 ^ (100 * m) ≤ k := Nat.pow_le_of_le_log
    (ne_of_gt ((by positivity : 0 < 2 ^ (3 * threshold j)).trans_le hi)) (by unfold m; omega)
  have hs := slack (show 64 ≤ m by omega)
  have h1 : 4800000 * m ≤ 2 ^ m := by
    have := Nat.mul_le_mul_right m (show 1 ≤ m by omega)
    omega
  refine ⟨m, hm, hk, Nat.lt_pow_of_log_lt (by decide) (by unfold m; omega),
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1024 ≤ 100 * m)).trans hk, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc]
    apply le_trans (Nat.mul_le_mul_right _ h1)
    rwa [← pow_add, show m + 99 * m = 100 * m by omega]
  · intro N hN
    apply enough_of_budget (L := 40) (by decide)
    apply le_trans (Nat.mul_le_mul_right (2 ^ 40)
      (show 16 * 40 * 2 ^ (j + 3) ≤ 2 ^ m by omega))
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_add, ← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (m + 40) * 2 ≤ 100 * m)).trans
      (hk.trans hN)
  · apply enough_of_budget (L := 240 * m) (by omega)
    have h2 : 16 * (240 * m) * 2 ^ (j + 3) ≤ 2 ^ m := by
      have := Nat.mul_le_mul_left m hj
      rw [mul_assoc, mul_assoc]
      omega
    apply le_trans (Nat.mul_le_mul_right _ h2)
    rw [← pow_add, show m + 98 * m = 99 * m by omega]

end Cutoffs

section Defeat
open Finset
variable {G : PhysicalGraph} {E W D : Finset G.Edge} {J : FiniteMultiGraph} {j : ℕ}

/-- A translation within the whole space only permutes the completions. -/
lemma Majority.shift {V : Submodule F₂ G.Word} (h : Majority G W V 0 j)
    {x : G.Word} (hx : x ∈ V) : Majority G W V x j := by
  let f (z : V) := z - (⟨x,hx⟩ : V)
  have h' (z : V) : x + (f z).val = 0 + z.val := by
    change x + (z.val - x) = _
    abel
  unfold Majority at *
  apply lt_of_lt_of_le h
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (fun z => ⟨f z.val, by rw [h']; exact z.property⟩)
    (fun _ _ he => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))))

private lemma incompatible {α β : Type} [Finite α] [Finite β] (e : α ≃ β)
    (p : α → Prop) (q : β → Prop) (h : ∀ z, p z → ¬ q (e z)) :
    (Nat.card {z // p z} : ℝ) + Nat.card {z // q z} ≤ (Nat.card β : ℝ) := by
  classical
  let f : {z // p z} ⊕ {z // q z} → β := Sum.elim (fun z => e z.val) Subtype.val
  have hi : Function.Injective f := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (Subtype.ext (e.injective he))
    · exact (h _ a.property ((show e a.val = b.val from he).symm ▸ b.property)).elim
    · exact (h _ b.property ((show a.val = e b.val from he) ▸ a.property)).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sum] at hc
  exact_mod_cast hc

/-- Translate the old space, retaining the values prescribed on B. -/
theorem Model.defeat (M : Model G E J) (hD : D ⊆ E)
    {P : Finset J.Vertex} {B : Finset J.Edge} {A : Finset (Finset J.Edge)} {L b : ℕ}
    (hB : verts J B ⊆ P) (hz : ∀ x ∈ M.lift D, ∀ e ∈ B, x e = 0)
    (hp : M.marks W ⊆ P) (ha : Packing J P L A)
    (ho : ∀ C ∈ A, options J (M.lift D) C ≤ 2 ^ b)
    (hL : 0 < L) (hN : Sufficient j L b A.card)
    (x : J.CycleSpace) (hx : ∀ e, x.val e ≠ 0 → J.src e ∈ P) :
    ∃ v : J.CycleSpace, (∀ e ∈ B, v.val e = x.val e) ∧
      ¬ Majority G W (space G D) (M.φ v).val j := by
  obtain ⟨y, hy, hzero, hhit⟩ := translate J B _ (M.le D) hz P hB A L b hL hN.1 ha ho
  let v := x + (⟨y, hy⟩ : J.CycleSpace)
  refine ⟨v, fun e he => show x.val e + y e = _ by rw [hzero e he, add_zero], ?_⟩
  intro h
  unfold Majority at h
  have hc := incompatible (M.restrict hD).toEquiv (fun z => hit J A (y + z.val))
    (fun z => useful G W ((M.φ v).val + z.val)) (by
      rintro z ⟨C,hC,hh⟩
      let z' : J.CycleSpace := ⟨z.val, M.le D z.property⟩
      change ¬ useful G W ((M.φ v).val + (M.φ z').val)
      rw [← Submodule.coe_add, ← map_add]
      apply M.obstruct ha hp
      refine ⟨C,hC,fun e he => ?_⟩
      have he0 : x.val e = 0 := by
        by_contra hn
        exact disjoint_left.mp (ha.1 C hC).2.2
          (mem_union_left _ (mem_image_of_mem _ he)) (hx e hn)
      change x.val e + y e + z.val e ≠ 0
      rw [he0, zero_add]
      exact hh e he)
  rw [Nat.card_congr (M.restrict hD).toEquiv] at hhit
  have hineq := mul_le_mul_of_nonneg_right hN.2 (Nat.cast_nonneg (α := ℝ) (Nat.card (space G D)))
  linarith only [hineq, hhit, h, hc]

end Defeat

section Loss
open Finset
variable {G : PhysicalGraph} {n j i k : ℕ} {T : Trace G n}

private lemma options_le (J : FiniteMultiGraph) (U : Submodule F₂ J.EdgeWord)
    (C : Finset J.Edge) {b : ℕ} (hb : C.card ≤ b) : options J U C ≤ 2 ^ b := by
  classical
  refine le_trans (Nat.card_le_card_of_injective _ (Subtype.val_injective
    (p := (· ∈ Set.range fun z : U => fun e : ↥C => z.val e.val)))) ?_
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, F₂] using
    Nat.pow_le_pow_right (by decide : 0 < 2) hb

/-- Short cycles contradict the unrestricted majority. Otherwise a packing with
few choices per circuit contradicts the majority in a prescribed word. -/
private theorem Window.impossible (w : Window T j i k) : False := by
  classical
  obtain ⟨m, hm, hlo, hhi, hk, hcost, hshort, hlong⟩ := w.cutoffs
  have hk2 : 2 ≤ k := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 1 ≤ 1024)).trans hk
  have hik : i ≤ k := by rw [w.hk]; omega
  have hr := w.rank k (w.ha.trans hik) le_rfl
  obtain ⟨J, φ, p, hconn, hc, hc'⟩ := reduce G (T.H k) (hr.symm ▸ hk2)
  let M : Model G (T.H k) J := ⟨φ, p, hc'⟩
  have hc3 (v) : J.degree v ≤ 3 := (hc v).le
  have hv : J.vertexCount + 2 = 2*k := by
    have h := J.order_add_two_eq_twice_rank_add_deficit hconn hc3
    have hJ : J.cycleRank = k := (φ.trans (spaceEquiv G (T.H k))).finrank_eq.trans hr
    simpa [FiniteMultiGraph.cubicDeficit, hc, hJ] using h

  let W := T.H (threshold j)
  let P := M.marks W
  have hp : P.card ^ 2 ≤ 4*k := by
    have h : P.card ≤ T.M (threshold j) := (M.marks_card W).trans (Nat.le_succ _)
    have h' := (Nat.pow_le_pow_left h 2).trans (w.mark.le.trans hik)
    omega
  have hs (A) (ha : Packing J P 40 A) : A.card ^ 2 < k := by
    by_contra! hA
    obtain ⟨v, _, hbad⟩ := M.defeat (D := T.H k) (B := ∅) (W := W)
      (Subset.refl _) (by simp [verts]) (by simp) (Subset.refl _) ha
      (fun C h => options_le _ _ _ (ha.1 C h).2.1) (by decide) (hshort _ hA)
      0 (by simp)
    exact hbad (w.global_majority.shift (M.φ v).property)

  obtain ⟨b, hb⟩ := w.blocks
  obtain ⟨S, hS, hsize, x, hx, allow⟩ := w.prescribe hb
  let B := M.reps S
  let u := M.φ.symm ⟨x,hx⟩
  have hB : 8192 * B.card ≤ k := (Nat.mul_le_mul_left _ (M.reps_card S)).trans hsize
  obtain ⟨x₀, D, hx₀, hagree, hPD, hBD, hzero, hD⟩ :=
    sparse J k hk (by omega) P hp (fun v _ => hc v) hs B hB u.val u.property
  let U := M.lift (T.H i)
  have hU := M.le (T.H i)
  obtain ⟨F, hF, hends⟩ := active_bound J U hU (M.closed _)
  have hrU : Module.finrank F₂ U = i :=
    ((M.restrict (T.mono hik)).trans (spaceEquiv G (T.H i))).finrank_eq.trans
      (w.rank i w.ha hik)
  have hsmall : 10000 * (D ∪ F).card ≤ 191*k := by
    have := card_union_le D F
    have := w.hk
    omega
  obtain ⟨A, ha, hA, ho⟩ := many J U k (240*m) (98*m) (2^(99*m)) (D ∪ F)
    hsmall (by rw [← mul_assoc 2 240]; exact hcost) (by omega) (fun V hV hv' =>
      low_cycle J U hU k m hm hlo hhi (by omega) (by omega) hc3 V hv' fun v h =>
        ⟨hc v, hends v (fun he => h (hV (mem_union_right _ he)))⟩)
  obtain ⟨v, hvB, hbad⟩ := M.defeat (T.mono hik) (B := B) (W := W)
    (hBD.trans subset_union_left) (M.vanishes hS) (hPD.trans subset_union_left)
    ha ho (by positivity) (hA.symm ▸ hlong) ⟨x₀,hx₀⟩
    (fun e he => mem_union_left _ (hzero e he))
  apply hbad
  apply w.local_majority hb (M.φ v).property
  apply allow
  have h := M.agrees (hS.trans sdiff_subset) (x := v) (y := u)
    (fun e he => (hvB e he).trans (hagree e he))
  simpa only [u, LinearEquiv.apply_symm_apply] using h

theorem loss (G : PhysicalGraph) (T : Trace G n) (j : ℕ)
    (hj : 5 ≤ j) (hf : threshold (j+1) ≤ T.f) : Loss T j := by
  by_contra hl
  obtain ⟨_, _, w⟩ := findWindow T hj hf hl
  exact w.impossible

end Loss

end Erdos1016.Direct
