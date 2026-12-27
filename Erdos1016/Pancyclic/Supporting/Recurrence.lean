module

public import Erdos1016.Pancyclic.Supporting.Extremal.Witness.LeastMissing
public import Erdos1016.Pancyclic.Supporting.Extremal.Capacity.CycleLengthComposition
public import Erdos1016.Pancyclic.Supporting.Extremal.CompleteGraphWitness
public import Erdos1016.Pancyclic.Supporting.Extremal.PancyclicGraphTransfer

@[expose] public section

/-! # Greedy unions and the density drop at tower scales -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

section Trace
open ShortProof Extremal

/-- At threshold t, take the first union whose rank reaches t.
A rank jump repeats that union at successive thresholds. -/
structure Trace (G : PhysicalGraph) (n : ℕ) where
  f : ℕ
  H : ℕ → Finset G.Edge
  start : H 0 = ∅
  mono : Monotone H
  step : ∀ t, t < f →
    (t < G.restrictedCycleRank (H t) ∧ H (t + 1) = H t) ∨
    (G.restrictedCycleRank (H t) = t ∧ ∃ C : G.CycleWord,
      H (t + 1) = H t ∪ G.edgeSupport C.1 ∧
      SupportedPrefix G (H t) (G.wordLength C.1 - 1))
  final : n ≤ (H f).card
  bound : f ≤ G.cycleRank

variable {G : PhysicalGraph} {n : ℕ}
def Trace.M (T : Trace G n) (t : ℕ) := (T.H t).card + 1
def Trace.q (T : Trace G n) (t : ℕ) : ℝ := T.M t / (2 : ℝ) ^ t
def threshold (j : ℕ) := expTower j / 8
def eps (j : ℕ) : ℝ := 1 / 2 ^ (j + 3)
def Loss (T : Trace G n) (j : ℕ) : Prop :=
  T.q (threshold (j+1)) ≤ (1 / 2 + eps j) * T.q (threshold j)

end Trace

section Triangle
open Finset PhysicalGraph

/-- Among words containing a fixed triangle, only the triangle can be a cycle. -/
theorem triangle (G : PhysicalGraph) (L : ℕ) (hc : G.InitialCoverage L) :
    8 * L ≤ 7 * 2 ^ G.cycleRank + 16 := by
  classical
  by_cases hL : 3 ≤ L
  · obtain ⟨C, _, hC⟩ := mem_image.mp (hc (mem_Icc.mpr ⟨le_rfl, hL⟩))
    let E := G.edgeSupport C.1
    have hE : E.card = 3 := hC
    let T : G.CycleSpace := ⟨C.1, C.2.2.1⟩
    let f : G.CycleSpace →ₗ[F₂] G.RestrictedWord E :=
      ⟨⟨fun x => G.restrictWord E x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let S := univ.image fun z : LinearMap.ker f => T + z.1
    have large : 2 ^ G.cycleRank ≤ 8 * S.card := by
      have hr := Fintype.card_le_of_injective
        (fun x : LinearMap.range f => x.1) Subtype.val_injective
      have hcard : Fintype.card (G.RestrictedWord E) = 8 := by
        simp [RestrictedWord, RestrictedEdge, Fintype.card_fun, F₂, hE]
      dsimp [S]
      rw [← G.cycleSpace_card, BoundaryTrace.card_eq_card_range_mul_card_ker f,
        card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h)),
        card_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_right _ (hr.trans_eq hcard)
    have fixed (x : G.CycleSpace) (hx : x ∈ S) : G.extendWord E (f x) = C.1 := by
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      rw [map_add, LinearMap.mem_ker.mp z.2, add_zero]
      exact G.extend_restrict_of_outside_zero E C.1 (by simp [E, edgeSupport])
    have sub : insert 0 (Icc 4 L) ⊆ Sᶜ.image (fun x => G.wordLength x.1) := by
      intro ℓ hℓ
      rcases mem_insert.mp hℓ with rfl | hℓ
      · refine mem_image.mpr ⟨0, mem_compl.mpr (fun h => C.2.1 ?_), ?_⟩
        · rw [← fixed 0 h, map_zero]
          exact map_zero (G.extendWordLinear E)
        · simp [wordLength, edgeSupport]
      obtain ⟨hl, hu⟩ := mem_Icc.mp hℓ
      obtain ⟨D, _, hD⟩ := mem_image.mp (hc (mem_Icc.mpr ⟨by omega, hu⟩))
      refine mem_image.mpr ⟨⟨D.1, D.2.2.1⟩, mem_compl.mpr (fun h => ?_), hD⟩
      have he : G.extendWord E (G.restrictWord E D.1) = C.1 := fixed _ h
      obtain ⟨e, hem⟩ := card_pos.mp (show 0 < E.card by omega)
      have hn : D.1 e ≠ 0 := by
        have ht : C.1 e ≠ 0 := (mem_filter.mp hem).2
        rw [← he] at ht
        simpa [extendWord, restrictWord, hem] using ht
      have hd : ¬G.edgeSupport D.1 ⊆ E := by
        intro hs
        have : ℓ ≤ 3 := hD ▸ hE ▸ card_le_card hs
        omega
      obtain ⟨d, hd, hde⟩ := not_subset.mp hd
      apply G.restrictCycle_boundary_ne_zero D E ⟨e, hem, hn⟩ ⟨d, hde, (mem_filter.mp hd).2⟩
      rw [← G.restrictedBoundary_eq_hostBoundary_extend, he, C.2.2.1]
    have h := (card_le_card sub).trans card_image_le
    rw [card_insert_of_not_mem (by simp), Nat.card_Icc] at h
    have hs := card_add_card_compl S
    rw [G.cycleSpace_card] at hs
    omega
  · omega

end Triangle

section Greedy
open ShortProof

/-- Take the first union at each rank threshold. Stop once all required lengths occur. -/
theorem greedy (G : PhysicalGraph) (n : ℕ) (hn : 3 ≤ n) (h : G.InitialCoverage n) :
    Nonempty (Trace G n) := by
  classical
  have advance (t : ℕ) (E : Finset G.Edge) :
      ∃ F, E ⊆ F ∧ (¬ SupportedPrefix G E n → t ≤ G.restrictedCycleRank E →
        t + 1 ≤ G.restrictedCycleRank F ∧
        ((t < G.restrictedCycleRank E ∧ F = E) ∨
          (G.restrictedCycleRank E = t ∧ ∃ C : G.CycleWord,
            F = E ∪ G.edgeSupport C.1 ∧ SupportedPrefix G E (G.wordLength C.1 - 1)))) := by
    by_cases hs : ¬ SupportedPrefix G E n ∧ G.restrictedCycleRank E = t
    · let miss (k : ℕ) := 3 ≤ k ∧ k ≤ n ∧
        ¬ ∃ C : G.CycleWord, G.wordLength C.1 = k ∧ G.edgeSupport C.1 ⊆ E
      have hex : ∃ k, miss k := by
        by_contra hall
        apply hs.1
        intro k h3 hle
        by_contra hno
        exact hall ⟨k, h3, hle, hno⟩
      have hk : miss (Nat.find hex) := Nat.find_spec hex
      obtain ⟨C, _, hl⟩ := Finset.mem_image.mp (h (Finset.mem_Icc.mpr ⟨hk.1, hk.2.1⟩))
      have hr := RestrictedCycles.restrictedCycleRank_lt_of_new_cycle G E
        (E ∪ G.edgeSupport C.1) C Finset.subset_union_left Finset.subset_union_right
        (fun hsub => hk.2.2 ⟨C, hl, hsub⟩)
      rw [hs.2] at hr
      refine ⟨_, Finset.subset_union_left, fun _ _ => ⟨hr, Or.inr ⟨hs.2, C, rfl, ?_⟩⟩⟩
      change G.wordLength C.1 = Nat.find hex at hl
      intro k h3 hlt
      have hk' : k < Nat.find hex := by omega
      by_contra habs
      exact Nat.find_min hex hk' ⟨h3, hk'.le.trans hk.2.1, habs⟩
    · refine ⟨E, Finset.Subset.refl E, fun hE ht => ?_⟩
      have hlt := lt_of_le_of_ne ht (fun he => hs ⟨hE, he.symm⟩)
      exact ⟨hlt, Or.inl ⟨hlt, rfl⟩⟩
  choose advanceAt hnext using advance
  let H : ℕ → Finset G.Edge := Nat.rec ∅ advanceAt
  have stop : ∃ t, SupportedPrefix G (H t) n ∨ G.restrictedCycleRank (H t) < t :=
    ⟨G.cycleRank + 1, Or.inr (Nat.lt_succ_of_le (G.restrictedCycleRank_le _))⟩
  have step (t) (ht : t < Nat.find stop) :=
    (hnext t (H t)).2 (fun h => Nat.find_min stop ht (.inl h))
      (le_of_not_gt (fun h => Nat.find_min stop ht (.inr h)))
  have hf : Nat.find stop ≤ G.restrictedCycleRank (H (Nat.find stop)) := by
    cases he : Nat.find stop with
    | zero => exact Nat.zero_le _
    | succ t => exact (step t (by omega)).1
  have hp := (Nat.find_spec stop).resolve_right (not_lt_of_ge hf)
  obtain ⟨C, hlen, hsub⟩ := hp n hn le_rfl
  have hcard : G.wordLength C.1 ≤ (H (Nat.find stop)).card := Finset.card_le_card hsub
  rw [hlen] at hcard
  exact ⟨⟨Nat.find stop, H, rfl, monotone_nat_of_le_succ (fun t => (hnext t (H t)).1),
    fun t ht => (step t ht).2, hcard,
    hf.trans (G.restrictedCycleRank_le _)⟩⟩

end Greedy

section Density
open ShortProof

variable {G : PhysicalGraph} {n : ℕ}

/-- Every positive threshold includes the first cycle. -/
private theorem Trace.two_le (T : Trace G n) {t : ℕ} (h : 1 ≤ t) (ht : t ≤ T.f) :
    2 ≤ (T.H t).card := by
  classical
  rcases T.step 0 (h.trans ht) with ⟨hr, _⟩ | ⟨_, C, hC, _⟩
  · simp [T.start, empty_restricted_rank] at hr
  obtain ⟨e, he⟩ := Function.ne_iff.mp C.2.1
  have hv : G.src e ∈ G.usedVertices C.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩
  apply le_trans _ (Finset.card_le_card (T.mono h))
  rw [hC, ← C.2.2.2.2 _ hv]
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)

/-- The old union supports all shorter lengths, so its size controls the next increment. -/
theorem Trace.double (T : Trace G n) {t : ℕ} (h : 1 ≤ t) (ht : t < T.f) :
    T.M (t + 1) ≤ 2 * T.M t := by
  unfold M
  rcases T.step t ht with ⟨_, he⟩ | ⟨_, C, he, hp⟩
  · rw [he]; omega
  have hl : G.wordLength C.1 ≤ (T.H t).card + 1 := by
    by_cases h3 : 3 ≤ G.wordLength C.1 - 1
    · obtain ⟨D, hD, hsub⟩ := hp _ h3 le_rfl
      have hd : G.wordLength D.1 ≤ (T.H t).card := Finset.card_le_card hsub
      omega
    · have := T.two_le h ht.le
      omega
  rw [he]
  unfold PhysicalGraph.wordLength at hl
  have := Finset.card_union_le (T.H t) (G.edgeSupport C.1)
  omega

theorem Trace.q_mono (T : Trace G n) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T.f) : T.q t ≤ T.q s := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t h ih =>
    apply le_trans _ (ih (by omega))
    unfold q
    rw [pow_succ, div_mul_eq_div_div_swap]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by norm_num), mul_comm]
    exact_mod_cast T.double (hs.trans h) ht

/-- Charge each new cycle to the preceding rank by the triangle bound. -/
theorem Trace.M_bound (T : Trace G n) {s : ℕ} (hf : s ≤ T.f) :
    8 * T.M s ≤ 7 * 2 ^ s + 24 * s + 1 := by
  unfold M
  induction s with
  | zero => simp [T.start]
  | succ s ih =>
    specialize ih (by omega)
    rw [pow_succ]
    rcases T.step s hf with ⟨_, he⟩ | ⟨hr, C, he, hp⟩
    · rw [he]; omega
    have hb := triangle _ _ (initialCoverage_of_prefix G _ _ hp)
    rw [G.restrictPhysical_cycleRank, hr] at hb
    rw [he]
    unfold PhysicalGraph.wordLength at hb
    have := Finset.card_union_le (T.H s) (G.edgeSupport C.1)
    omega

theorem Trace.q_bound (T : Trace G n) {s : ℕ} (hs : 16 ≤ s) (hf : s ≤ T.f) :
    T.q s ≤ 9 / 10 := by
  have h : 5 * (24 * s + 1) ≤ 2 ^ s := by
    clear hf
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s hs ih => rw [pow_succ]; omega
  have hb := T.M_bound hf
  unfold q
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (show T.M s * 10 ≤ 9 * 2 ^ s by omega)

end Density

section Threshold
open Extremal

theorem threshold_pow {j m : ℕ} (hm : m + 3 ≤ 8 * threshold j) :
    2 ^ m ≤ threshold (j+1) := by
  rw [threshold, expTower, Nat.le_div_iff_mul_le (by decide)]
  rw [show 8 = 2 ^ 3 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (hm.trans (Nat.mul_div_le _ _))

theorem threshold_big {j : ℕ} (hj : 5 ≤ j) : 2 ^ (20020 + j) ≤ threshold j := by
  induction j, hj using Nat.le_induction with
  | base =>
    apply threshold_pow (j := 4)
    decide
  | succ j _ ih =>
    apply threshold_pow
    have := (succ_le_two_pow (20020 + j)).trans ih
    omega

end Threshold

section Window
open ShortProof

variable {G : PhysicalGraph} {n : ℕ}

def Trace.P (T : Trace G n) (t : ℕ) := T.H (t+1) \ T.H t

def space (G : PhysicalGraph) (E : Finset G.Edge) : Submodule F₂ G.Word where
  carrier := {x | G.boundary x = 0 ∧ ∀ e, e ∉ E → x e = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by simp [hx, hy], fun e he => by simp [hx' e he, hy' e he]⟩
  zero_mem' := ⟨map_zero _, fun _ _ => rfl⟩
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    exact ⟨by simp [hx], fun e he => by simp [hx' e he]⟩

abbrev Trace.Z (T : Trace G n) (t : ℕ) := space G (T.H t)

def err (j : ℕ) : ℝ := eps j / 2 ^ (20000 : ℕ)
def zeta (j : ℕ) : ℝ := eps j / 2 ^ (18000 : ℕ)
def eta (j : ℕ) : ℝ := eps j / 100

/-- Data from a failed density drop. The extra step at k supplies the prefix. -/
structure Window (T : Trace G n) (j i k : ℕ) : Prop where
  big : 2 ^ (20020 + j) ≤ threshold j
  hi : 2 ^ (3 * threshold j) ≤ i
  hk : k = 2 ^ 20 * i
  hf : k < T.f
  ha : threshold j ≤ i
  mark : T.M (threshold j) ^ 2 < i
  rank : ∀ t, threshold j ≤ t → t ≤ k → G.restrictedCycleRank (T.H t) = t
  ratio : ∀ t, threshold j ≤ t → t ≤ k → (1/2 + eps j) * T.q (threshold j) < T.q t
  near : ∀ t, i ≤ t → t ≤ k →
    (1 - err j) * 2 ^ (k-t) * T.M t ≤ ((T.P k).card : ℝ)

def outside (G : PhysicalGraph) (E : Finset G.Edge) (x : G.Word) :=
  (G.edgeSupport x \ E).card

def useful (G : PhysicalGraph) (E : Finset G.Edge) (x : G.Word) : Prop :=
  ∃ C : G.CycleWord, (∃ e ∈ E, C.1 e ≠ 0) ∧ ∀ e, e ∉ E → C.1 e = x e

def Majority (G : PhysicalGraph) (E : Finset G.Edge) (U : Submodule F₂ G.Word)
    (x : G.Word) (j : ℕ) : Prop :=
  (1/2 + eps j / 2) * (Nat.card U : ℝ) <
    (Nat.card {z : U // useful G E (x + z.val)} : ℝ)

def Blocks (T : Trace G n) (j i k : ℕ) (b : ℕ → G.Edge) : Prop :=
  ∀ t, i ≤ t → t < k → b t ∈ T.P t ∧
    ∃ A : Finset G.Edge, A ⊆ T.P t ∧ (1 - zeta j) * T.M t ≤ (A.card : ℝ) ∧
      ∀ x ∈ T.Z k, ∀ e ∈ A, x e = x (b t)

def Allowed (i k : ℕ) (b : ℕ → G.Edge) (x : G.Word) : Prop :=
  ∀ t, i + 16384 ≤ t → t ≤ k → ∀ v : F₂,
    ∃ g, t - 16384 ≤ g ∧ g < t ∧ x (b g) = v

end Window

section FindWindow
variable {G : PhysicalGraph} {n j : ℕ}

/-- Average the telescoping losses of density over consecutive windows. -/
private theorem smallDrop (q : ℕ → ℝ) (B : ℕ) (c : ℝ) (hB : 0 < B)
    (h : q 0 - q B ≤ B * c) : ∃ s < B, q s - q (s+1) ≤ c := by
  have hs : ∑ s ∈ Finset.range B, (q s - q (s+1)) ≤ ∑ _ ∈ Finset.range B, c := by
    rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact h
  simpa using Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hB.ne') hs

private theorem near_of_density (T : Trace G n) {t k : ℕ} (htk : t ≤ k)
    (h : (1 - err j) * T.q t ≤ 2 * T.q (k+1) - T.q k) :
    (1 - err j) * 2 ^ (k-t) * T.M t ≤ ((T.P k).card : ℝ) := by
  have hm := T.mono (Nat.le_succ k)
  calc
    _ = (1 - err j) * T.q t * 2 ^ k := by
      rw [Trace.q, pow_sub₀ _ (by norm_num) htk, div_eq_mul_inv]; ring
    _ ≤ (2 * T.q (k+1) - T.q k) * 2 ^ k := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [Trace.P, Finset.card_sdiff hm, Nat.cast_sub (Finset.card_le_card hm)]
      simp only [Trace.q, Trace.M, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      ring

/-- A failed density drop leaves a long stretch of near-doubling steps.
We compare the endpoint densities directly to avoid estimating a product. -/
theorem findWindow (T : Trace G n) (hj : 5 ≤ j)
    (hf : threshold (j+1) ≤ T.f) (hl : ¬ Loss T j) : ∃ i k, Window T j i k := by
  let R := threshold j
  let B := 2 ^ (20005 + j)
  let A (s : ℕ) := 2 ^ (3 * R + 21*s)
  have hbig := threshold_big hj
  have hR : 16 ≤ R := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ 20020 + j by omega)).trans hbig
  have hB : 0 < B := by unfold B; positivity
  have hfit : A B ≤ threshold (j+1) := by
    have hb : B * 2 ^ 15 ≤ R := by
      unfold B
      rw [← pow_add, show 20005 + j + 15 = 20020 + j by omega]
      exact hbig
    exact threshold_pow (by omega)
  have ha (s : ℕ) : 2 ^ (3 * R) ≤ A s := Nat.pow_le_pow_right (by decide) (by omega)
  have ha' (s : ℕ) : R ≤ A s := le_trans (by omega : R ≤ 3 * R)
    (le_trans Nat.lt_two_pow_self.le (ha s))
  have hRf := (ha' B).trans (hfit.trans hf)
  have ratio (t : ℕ) (ht : R ≤ t) (ht' : t ≤ threshold (j+1)) :
      (1/2 + eps j) * T.q R < T.q t :=
    (lt_of_not_ge hl).trans_le (T.q_mono (by omega) ht' hf)
  have half (t : ℕ) (ht : R ≤ t) (ht' : t ≤ threshold (j+1)) :
      T.q R / 2 < T.q t := by
    apply lt_of_le_of_lt _ (ratio t ht ht')
    linarith only [show 0 ≤ eps j * T.q R by unfold eps Trace.q; positivity]
  have he : (B : ℝ) * err j = 4 := by
    unfold B err eps
    rw [Nat.cast_pow, Nat.cast_ofNat, show 20005+j = j+3+20000+2 by omega, pow_add, pow_add]
    field_simp; ring
  have hzero : A 0 ≤ T.f := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (hfit.trans hf)
  have hloss : T.q (A 0) - T.q (A B) ≤ B * (err j * T.q R / 4) := by
    rw [← mul_div_assoc, ← mul_assoc, he]
    linarith only [T.q_mono (by omega) (ha' 0) hzero,
      show 0 ≤ T.q (A B) by unfold Trace.q; positivity]
  obtain ⟨s, hs, hd⟩ := smallDrop (T.q ∘ A) _ _ hB hloss
  let i := A s
  let k := 2 ^ 20 * i
  have hnext : k < A (s+1) := by
    unfold k i A
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have htop : A (s+1) ≤ threshold (j+1) :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hfit
  have hk := hnext.trans_le htop
  refine ⟨i, k, hbig, ha s, rfl, hk.trans_le hf, ha' s, ?_, ?_, ?_, ?_⟩
  · have hq : T.q R ≤ 1 := (T.q_bound hR hRf).trans (by norm_num)
    rw [Trace.q, div_le_iff₀ (by positivity), one_mul] at hq
    have hM : T.M R ≤ 2 ^ R := by exact_mod_cast hq
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hM 2)
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right (by decide) (show R * 2 < 3 * R by omega)).trans_le (ha s)
  · intro t ht htk
    rcases T.step t (htk.trans_lt (hk.trans_le hf)) with ⟨_, hp⟩ | ⟨hr, _⟩
    · have hq : T.q (t+1) = T.q t / 2 := by
        rw [Trace.q, Trace.q, Trace.M, hp, pow_succ, div_mul_eq_div_div]
        rfl
      linarith only [hq, half (t+1) (by omega) (by omega),
        T.q_mono (by omega) ht (htk.trans (hk.le.trans hf))]
    · exact hr
  · exact fun t ht ht' => ratio t ht (ht'.trans hk.le)
  · intro t hit htk
    have hm := T.q_mono (s := i) (by have := ha' s; omega) hit (htk.trans (hk.le.trans hf))
    have hm' := T.q_mono (s := k+1) (by omega) hnext (htop.trans hf)
    have ht : R ≤ t := (ha' s).trans hit
    have hm'' := T.q_mono (by omega) htk (hk.le.trans hf)
    change T.q i - T.q (A (s+1)) ≤ _ at hd
    have he' := mul_le_mul_of_nonneg_left (half t ht (htk.trans hk.le)).le
      (show 0 ≤ err j by unfold err eps; positivity)
    apply near_of_density T htk
    linarith only [hd, hm, hm', hm'', he']

end FindWindow

section Conclusion
open Extremal Problem1016

variable {G : PhysicalGraph} {n : ℕ}

private theorem threshold_lower {j : ℕ} (hj : 5 ≤ j) : 16 ≤ threshold j :=
  le_trans (by decide : 16 ≤ threshold 4)
    (Nat.div_le_div_right (expTower_strictMono.monotone (by omega : 4 ≤ j)))

/-- The extra one in the denominator absorbs each error term. -/
private theorem decay (T : Trace G n)
    (loss : ∀ j, 5 ≤ j → threshold (j+1) ≤ T.f → Loss T j)
    (j : ℕ) (hj : 5 ≤ j) (hf : threshold j ≤ T.f) :
    T.q (threshold j) ≤ 32 / (2 ^ j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => linarith [T.q_bound (threshold_lower le_rfl) hf]
  | succ j hj ih =>
    have hm : threshold j ≤ threshold (j+1) :=
      Nat.div_le_div_right (expTower_lt_succ j).le
    apply (show T.q _ ≤ _ from loss j hj hf).trans
    refine (mul_le_mul_of_nonneg_left (ih (hm.trans hf)) (by unfold eps; positivity)).trans ?_
    have hd : 1 / 2 + eps j = (4 * (2 : ℝ) ^ j + 1) / (2 ^ j * 8) := by
      rw [eps, pow_add]
      field_simp
      ring
    rw [hd, div_mul_div_comm, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]

private theorem rank_bound (T : Trace G n) (hn : 3 ≤ n)
    (loss : ∀ j, 5 ≤ j → threshold (j+1) ≤ T.f → Loss T j) :
    Nat.clog 2 n + logStar n ≤ T.f + 7 := by
  have hnM : n ≤ T.M T.f := T.final.trans (Nat.le_succ _)
  have hf : 1 ≤ T.f := by
    by_contra! h
    have h' : T.f = 0 := by omega
    simp [Trace.M, h', T.start] at hnM
    omega
  have hn₂ : n ≤ 2 ^ (T.f + 1) := by
    have h₁ : T.M 1 ≤ 4 := by have := T.M_bound hf; omega
    have hq : T.q T.f ≤ 2 := by
      refine (T.q_mono le_rfl hf le_rfl).trans ?_
      rw [Trace.q, pow_one, div_le_iff₀ (by norm_num)]
      norm_num
      exact_mod_cast h₁
    rw [Trace.q, div_le_iff₀ (by positivity)] at hq
    rw [pow_succ']
    exact hnM.trans (by exact_mod_cast hq)
  by_cases hs : logStar n ≤ 6
  · have := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp hn₂
    omega
  let j := logStar n - 2
  have hj : 5 ≤ j := by omega
  have htf : threshold j ≤ T.f := by
    have ht : T.f + 1 > expTower j := by
      by_contra! h
      have h' := logStar_min_le (j := j+1) (n := n)
        (by rw [expTower]; exact hn₂.trans (Nat.pow_le_pow_right (by decide) h))
      omega
    exact (Nat.div_le_self _ _).trans (by omega)
  have hmin := le_trans (by decide : 1 ≤ 16) (threshold_lower hj)
  have hq : T.q T.f ≤ 32 / 2 ^ j := by
    apply (T.q_mono hmin htf le_rfl).trans
    apply (decay T loss j hj htf).trans
    gcongr
    linarith
  rw [Trace.q, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (2 ^ j)] at hq
  have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < n by omega)
  have hpow : 2 ^ (j + (Nat.clog 2 n - 1)) < 2 ^ (T.f + 5) := by
    rw [pow_add, pow_add, mul_comm (2 ^ T.f)]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (hpred.trans_le hnM) (by positivity))
    norm_num
    exact_mod_cast hq
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- The direct recurrence implies the lower bound for the minimum excess. -/
theorem lower_of_loss (n : ℕ) (hn : 3 ≤ n)
    (loss : ∀ (G : PhysicalGraph) (T : Trace G n) (j : ℕ),
      5 ≤ j → threshold (j+1) ≤ T.f → Loss T j) :
    Nat.clog 2 n + logStar n ≤ h n + 8 := by
  obtain ⟨G, hG, he⟩ := Nat.sInf_mem (candidateExcesses_nonempty n)
  let H := physicalOfSimpleGraph G
  have hp := final_isPancyclic_of_isPancyclic G hn hG
  have hc : G.Connected := by
    rw [← physicalOfSimpleGraph_toSimpleGraph G]
    exact hp.1
  have hr : H.cycleRank = h n + 1 :=
    (physicalOfSimpleGraph_rank_eq_excess_add_one G hc hn hG).trans (congrArg (· + 1) he)
  obtain ⟨T⟩ := greedy H n hn hp.2.2
  exact (rank_bound T hn (loss H T)).trans (Nat.add_le_add_right (T.bound.trans_eq hr) 7)

end Conclusion

end Erdos1016.Direct
