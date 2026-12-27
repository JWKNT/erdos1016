module

public import Erdos1016.Pancyclic.Supporting.Centers
public import Erdos1016.Pancyclic.Supporting.Probability.Moments.PairLinkCount
public import Erdos1016.Pancyclic.Supporting.Cycles.Selection.RetainedHighGirth
public import Erdos1016.Pancyclic.Supporting.Graph.Multigraph.InducedDeletionBounds
public import Erdos1016.Pancyclic.Supporting.LowRuns

@[expose] public section

/-! # Short cycles and the branching bound -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Strong

section Basic

open Direct FiniteMultiGraph

variable (G : FiniteMultiGraph)

/-- No circuit of length at most twice the walk radius. -/
def Long (J : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ C ⊆ G.internalEdges J, circuit G C → 2 * s < C.card

/-- The bound on branching, applied inside a region of large girth. -/
def Branch (J : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ W ⊆ J, (s-1) * (2 * (G.internalEdges W).card - 2 * W.card) ≤ W.card * Nat.log 2 W.card

/-- Any small cut in H has a small side. -/
def NoSplit (H : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ B ⊆ H, (G.cutEdges B ∩ G.internalEdges H).card ≤ 2 * (384*s) →
    B.card < 16 * (384*s) ∨ (H \ B).card < 16 * (384*s)

/-- The cycles we count stay away from the boundary. -/
def Deep (H K : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ x ∈ K, cloud G ∅ (2*(s/32)) x ⊆ H

/-- The exceptional partners of a cycle meet a small neighborhood. -/
def LocalLinks (K : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ C D : Finset G.Vertex, C ⊆ K → D ⊆ K → Disjoint C D →
    C.card ≤ 384*s → D.card ≤ 384*s →
    (G.cutEdges C).card ≤ C.card → (G.cutEdges D).card ≤ D.card →
    2 ≤ Nat.card (SeedPairCorrelation.Links G C D) →
    Nat.card (SeedPairCorrelation.Links G C D) ≤ s/2 + 1 ∧
    ∃ x ∈ C, ∃ y ∈ D, Near G ∅ (2*(s/32)) x y

def BallUpper (s : ℕ) : Prop :=
  ∀ x, (cloud G ∅ (2*(s/32)) x).card ≤ 3 * 2 ^ (2*(s/32))

def BallLower (H : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ x, cloud G ∅ (s/32-1) x ⊆ H →
    16 * (384*s) ≤ (cloud G ∅ (s/32-1) x).card

end Basic

section Packing

/-- A large forest probability forces a large remaining region with a small cut. -/
theorem packing (G : FiniteMultiGraph) (P : Finset G.Vertex) (s : ℕ)
    (hG : G.toSimpleGraph.Connected) (hc : ∀ v, G.degree v = 3)
    (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800))
    (hlo : 2^(5*(s/2)) ≤ G.cycleRank) (hp : P.card ≤ 2^(s/8 + 1))
    (hq : 1/2 + 1/(2:ℝ)^(s/8 + 1) < G.regionForestProbability Pᶜ) :
    ∃ S : Finset G.Vertex, (∀ U, G.ShortCyclicRegion P (2*s) U → (S ∩ U).Nonempty) ∧
      16*(384*s) ≤ ((P ∪ S)ᶜ).card ∧
      (G.cutEdges ((P ∪ S)ᶜ)).card * (2:ℝ)^(s/5) ≤ ((P ∪ S)ᶜ).card := by
  let B : ℕ := 2^(9*s/4)
  have hB : 0 < B := by unfold B; positivity
  have hth : (((2*s : ℕ) : ℝ) + 1) * (2:ℝ)^(2*s) / (2*B) ≤ 1/(2:ℝ)^(s/8 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h : (2*s+1) * 2^(2*s) * 2^(s/8 + 1) ≤ B := by
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (show 2*s+1 ≤ 2^((s-1)/800) by omega)))
      unfold B
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (show (2*s+1) * 2^(2*s) * 2^(s/8 + 1) ≤ 2*B by omega)
  obtain ⟨F, _, _, _, hS, _, hhit⟩ :=
    G.exists_short_region_packing P (2*s) B _ hG hB hth hq
  let A := P ∪ F.biUnion id
  have hA : A.card ≤ B * (2*s+1) := by
    apply (Finset.card_union_le _ _).trans
    have hpB : P.card ≤ B := hp.trans (Nat.pow_le_pow_right (by decide)
      (show s/8 + 1 ≤ 9*s/4 by omega))
    rw [mul_add, mul_one]
    omega
  have hcut : 3*A.card * 2^(s/5) ≤ G.cycleRank := by
    apply le_trans _ hlo
    have hD : 3*A.card ≤ B * 2^((s-1)/800) := calc
      _ ≤ 3 * (B * (2*s+1)) := Nat.mul_le_mul_left _ hA
      _ = B * (3*(2*s+1)) := mul_left_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    apply le_trans (Nat.mul_le_mul_right _ hD)
    unfold B
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr : 7000*s ≤ G.cycleRank :=
    hb.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (s-1)/800 ≤ 5*(s/2) by omega)).trans hlo)
  have hlarge : G.cycleRank ≤ Aᶜ.card := by
    have ho := (G.marked_order_bounds P hG (fun v => (hc v).le) (fun v _ => hc v)).1
    have hv : A.card + Aᶜ.card = G.vertexCount := by
      rw [Finset.card_add_card_compl]; simp [FiniteMultiGraph.Vertex]
    have := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(s/5))).trans hcut
    omega
  refine ⟨F.biUnion id, hhit, le_trans (by omega) hlarge, ?_⟩
  have hcA := G.cut_card_le_three_mul_card A (fun v _ => (hc v).le)
  rw [G.cutEdges_compl]
  exact_mod_cast (Nat.mul_le_mul_right _ hcA).trans (hcut.trans hlarge)

end Packing

section Long
open Direct Finset

/-- Each vertex of an even support accounts for at least two incidences. -/
theorem circuit_card_le (G : FiniteMultiGraph) {C : Finset G.Edge}
    (hC : circuit G C) : (verts G C).card ≤ C.card := by
  let x : G.EdgeWord := fun e => if e ∈ C then 1 else 0
  have hd (v) (hv : v ∈ verts G C) : 2 ≤ G.selectedDegree x v := by
    have hp : 0 < G.selectedDegree x v := by
      rcases mem_union.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := mem_image.mp h
      · exact G.selectedDegree_src_pos (by simp [x, he])
      · exact G.selectedDegree_dst_pos (by simp [x, he])
    have heven : 2 ∣ G.selectedDegree x v := by
      apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [← G.boundary_apply_eq_selectedDegree]
      exact congrFun hC.2.1 v
    omega
  have h := (sum_le_sum hd).trans (sum_le_sum_of_subset (subset_univ (verts G C)))
  rw [G.sum_selectedDegree] at h
  have hcard : (verts G C).card * 2 ≤ 2 * C.card := by simpa [x] using h
  omega

/-- A hit on every short cyclic region leaves no short circuit outside the marks. -/
theorem long_of_hit (G : FiniteMultiGraph) (P S : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3)
    (hhit : ∀ U, G.ShortCyclicRegion P (2*s) U → (S ∩ U).Nonempty) :
    Long G (P ∪ S)ᶜ s := by
  intro C hsub hC
  by_contra! hsmall
  let U := verts G C
  have ho (v) (hv : v ∈ U) : v ∉ P ∧ v ∉ S := by
    rcases mem_union.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := mem_image.mp h
    · simpa only [mem_compl, mem_union, not_or] using (mem_filter.mp (hsub he)).2.1
    · simpa only [mem_compl, mem_union, not_or] using (mem_filter.mp (hsub he)).2.2
  have hi : C ⊆ G.internalEdges U := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_image_of_mem _ he),
      mem_union_right _ (mem_image_of_mem _ he)⟩
  have hv : U.card ≤ C.card := circuit_card_le G hC
  have hr : G.ShortCyclicRegion P (2*s) U := by
    refine ⟨fun v h => mem_compl.mpr (ho v h).1, hv.trans hsmall, ?_, ?_, ?_⟩
    · apply SimpleGraph.Connected.mono _ hC.2.2
      rintro v w ⟨hne, e, _, h⟩
      exact ⟨hne, e, h⟩
    · let x : G.EdgeWord := fun e => if e ∈ C then 1 else 0
      refine ⟨⟨⟨x, hC.2.1⟩, fun e h => if_neg (mt (@hi e) h)⟩, ?_⟩
      obtain ⟨e, he⟩ := hC.1
      intro hz
      have h : x e = 0 := congrArg (fun z : G.internalCycleSpace U => z.1.1 e) hz
      simp [x, he] at h
    · have h := G.sum_region_degree U
      simp only [hc, sum_const, smul_eq_mul] at h
      have := card_le_card hi
      omega
  obtain ⟨v, hv⟩ := hhit U hr
  exact (ho v (mem_inter.mp hv).2).2 (mem_inter.mp hv).1

end Long

section Branching
open Finset Direct Direct.Trials

/-- In a region of girth above twice the route length, the two endpoints
determine every dart, including those at forced turns. -/
private theorem branchKeys (J : FiniteMultiGraph) (V : Finset J.Vertex) (L : ℕ)
    (hg : ∀ C ⊆ J.internalEdges V, circuit J C → 2*(L+1) < C.card)
    (f : Bool → Equiv.Perm (CoreDart J V))
    (hr : ∀ d b, headV J d.val = tail J (f b d).val ∧ (f b d).val ≠ flipD J d.val) :
    ∃ key : Sample (CoreDart J V) L → ↥V × ↥V,
      ∀ x y, key x = key y → ∀ t ≤ L, atStep f x t = atStep f y t := by
  let p (s : Sample (CoreDart J V) L) (t : ℕ) := (atStep f s t).val
  have route (s) : Route J L (p s) := fun t _ => hr (atStep f s t) (Trials.bit s.1 t)
  have inside (s t) : tail J (p s t) ∈ V ∧ headV J (p s t) ∈ V := by
    have h := (mem_filter.mp (atStep f s t).property).2
    unfold p tail headV
    split
    · exact h
    exact h.symm
  refine ⟨fun s => (⟨_, (inside s 0).1⟩, ⟨_, (inside s L).2⟩), ?_⟩
  intro x y h t ht
  by_contra hn
  obtain ⟨C, hC, hs⟩ := walkExtract J L (p x) (p y) (route x) (route y)
    (congrArg (fun a : ↥V × ↥V => a.1.val) h)
    (congrArg (fun a : ↥V × ↥V => a.2.val) h) ⟨t, ht, fun e => hn (Subtype.ext e)⟩
  have hV (s) : (range (L+1)).image (fun t => (p s t).1) ⊆ J.internalEdges V := by
    intro e he
    obtain ⟨u, _, rfl⟩ := mem_image.mp he
    exact (atStep f s u).property
  have lo := hg C (hs.trans (union_subset (hV x) (hV y))) hC
  have hi := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_range] at hi
  omega

/-- The endpoint bound absorbs one turn. The remaining turns bound the branching. -/
private theorem branchArithmetic (L v d g : ℕ) (hv : 2 * v ≤ d) (hd : d ≤ 3 * v)
    (hg : g ≤ 2 * (3*v-d))
    (ht : 2^(Nat.log 2 v) * ((L+1) * (2^L * d)) ≤ 2^L * (v * v) +
      2^(Nat.log 2 v) * (L * (2^L * g) + Nat.log 2 v * (2^L * d))) :
    L * (d - 2*v) ≤ v * Nat.log 2 v := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
  rw [pow_succ] at h
  have hsq : v * v ≤ 2 ^ Nat.log 2 v * d := by
    exact (Nat.mul_le_mul_right v h.le).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv)
  have hturn : L * d ≤ L * g + Nat.log 2 v * d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ Nat.log 2 v * 2 ^ L by positivity)
    linarith only [ht, Nat.mul_le_mul_left (2^L) hsq]
  have hbranch : 3 * (d - 2*v) + g ≤ d := by omega
  linarith only [hturn, Nat.mul_le_mul_left L hbranch, Nat.mul_le_mul_left (Nat.log 2 v) hd]

/-- An integer supporting line for the exponential. Here `u` counts forced turns. -/
private theorem tangent (L u t : ℕ) :
    2^t * (L+1) ≤ 2^(L-u) + 2^t * (u+t) := by
  by_cases h : u+t ≤ L
  · have hb : L-(u+t)+1 ≤ 2^(L-(u+t)) := Nat.lt_two_pow_self
    rw [show L-u = t + (L-(u+t)) by omega, pow_add, ← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.mul_le_mul_left (2^t) (show L+1 ≤ u+t by omega)).trans (Nat.le_add_left _ _)

section Samples
variable {D : Type} [Fintype D] [DecidableEq D] (f : Bool → Equiv.Perm D) {L : ℕ}

private def forcedAt (x : Sample D L) :=
  ∑ i ∈ range L, fixed f (atStep f x i)

/-- Each string permutes the possible starting darts. -/
private theorem forcedTotal :
    (∑ x : Sample D L, forcedAt f x) = L * (2^L * ∑ d, fixed f d) := by
  unfold forcedAt
  rw [sum_comm]
  have h (i : ℕ) (w : Fin L → Bool) :
      (∑ d, fixed f (atStep f (w,d) i)) = ∑ d, fixed f d :=
    Equiv.sum_comp (steps f w i) (fixed f)
  simp only [Fintype.sum_prod_type, h, sum_const, card_univ, smul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, card_range]

/-- A route with `u` forced turns has at most `2^u` descriptions.
Thus all descriptions with any one pair of endpoints have weight at most `2^L`. -/
private theorem endpoint_weight {V : Type} [Fintype V] (key : Sample D L → V × V)
    (unique : ∀ x y, key x = key y → ∀ t ≤ L, atStep f x t = atStep f y t) :
    (∑ x : Sample D L, 2^(L - forcedAt f x)) ≤
      2^L * (Fintype.card V * Fintype.card V) := by
  classical
  rw [← Finset.sum_fiberwise univ key, ← Fintype.card_prod, mul_comm, ← card_univ,
    ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun z _ => ?_
  let S := univ.filter fun x => key x = z
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    have same : ∀ y ∈ S, ∀ w ∈ S, ∀ i ≤ L, atStep f y i = atStep f w i :=
      fun y hy w hw => unique y w ((mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm)
    have hf (y) (hy : y ∈ S) : forcedAt f y = forcedAt f x :=
      sum_congr rfl fun i hi => congrArg (fixed f) (same _ hy _ hx i (mem_range.mp hi).le)
    have hu : forcedAt f x ≤ L := by
      have h := sum_le_sum (s := range L)
        (fun i _ => show fixed f (atStep f x i) ≤ 1 by unfold fixed; split <;> decide)
      simpa [forcedAt] using h
    have hcard := preimages f S (fun y hy => (hf y hy).le) same
    calc
      _ = ∑ _y ∈ S, 2^(L - forcedAt f x) := sum_congr rfl fun y hy => by rw [hf y hy]
      _ = S.card * 2^(L - forcedAt f x) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2^(forcedAt f x) * 2^(L - forcedAt f x) := Nat.mul_le_mul_right _ hcard
      _ = 2^L := by rw [← pow_add, Nat.add_sub_of_le hu]
  · rw [show univ.filter (fun x => key x = z) = ∅ from not_nonempty_iff_eq_empty.mp hS,
      sum_empty]
    exact Nat.zero_le _

private theorem branch_excess {V : Type} [Fintype V] (key : Sample D L → V × V)
    (unique : ∀ x y, key x = key y → ∀ t ≤ L, atStep f x t = atStep f y t)
    (hv : 2 * Fintype.card V ≤ Fintype.card D) (hd : Fintype.card D ≤ 3 * Fintype.card V)
    (hg : (∑ d, fixed f d) ≤ 2 * (3 * Fintype.card V - Fintype.card D)) :
    L * (Fintype.card D - 2 * Fintype.card V) ≤ Fintype.card V * Nat.log 2 (Fintype.card V) := by
  let t := Nat.log 2 (Fintype.card V)
  apply branchArithmetic L _ _ _ hv hd hg
  have h := sum_le_sum (s := (univ : Finset (Sample D L)))
    (fun x _ => tangent L (forcedAt f x) t)
  rw [sum_const, sum_add_distrib, ← mul_sum, sum_add_distrib, forcedTotal] at h
  have ht := h.trans (Nat.add_le_add_right (endpoint_weight f key unique) _)
  simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] at ht
  simpa only [t, mul_comm, mul_assoc, mul_left_comm] using ht

end Samples

/-- High girth bounds the edge surplus of every induced region.
Peeling leaves preserves the surplus and can only decrease the right side. -/
theorem branching (J : FiniteMultiGraph) (W : Finset J.Vertex) (s : ℕ)
    (hc : ∀ v, J.degree v ≤ 3)
    (hg : ∀ C ⊆ J.internalEdges W, Direct.circuit J C → 2*s < C.card) :
    (s-1) * (2*(J.internalEdges W).card - 2*W.card) ≤ W.card * Nat.log 2 W.card := by
  cases s with
  | zero => simp
  | succ L =>
    obtain ⟨V,hV,hmin,hE⟩ := pruneSurplus J W
    obtain ⟨hmax, hsum, hledger⟩ := valence_ledger J V hc hmin
    have hsub : J.internalEdges V ⊆ J.internalEdges W := by
      intro e he
      obtain ⟨h,a,b⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h,hV a,hV b⟩
    obtain ⟨f,hr,hf,-⟩ := rawTurns J V ⊥ fun v hv => ⟨hmin v hv, hmax v⟩
    obtain ⟨key,unique⟩ := branchKeys J V L (fun C hC => hg C (hC.trans hsub)) f hr
    have hlo : 2 * V.card ≤ ∑ v ∈ V, valence J V v := by
      simpa [mul_comm] using sum_le_sum hmin
    have hd := branch_excess f key unique
      (by rw [Fintype.card_coe, dart_count]; exact hlo)
      (by rw [Fintype.card_coe, dart_count]; omega)
      (by
        rw [Fintype.card_coe, dart_count]
        change (∑ d, forced J V f d) ≤ _
        omega)
    rw [Fintype.card_coe, dart_count, hsum] at hd
    exact (Nat.mul_le_mul_left L (by omega :
      2 * (J.internalEdges W).card - 2 * W.card ≤
        2 * (J.internalEdges V).card - 2 * V.card)).trans
          (hd.trans (Nat.mul_le_mul (card_le_card hV) (Nat.log_mono_right (card_le_card hV))))

end Branching

end Erdos1016.Strong
