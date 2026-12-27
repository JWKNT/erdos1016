module

public import Erdos1016.Pancyclic.Core.Walks
public import Erdos1016.Pancyclic.Supporting.Cycles.Counting.TraceCycleMass

@[expose] public section

/-! # Removing common ends and counting simple cycles -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Strong

namespace Walk
open Nonbacktracking Matrix

private lemma product_nonneg (G : PhysicalGraph) {A D : Mat G}
    (ha : ∀ i j, 0 ≤ A i j) (hd : ∀ i j, 0 ≤ D i j) (i j : Dart G) :
    0 ≤ (A * D) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (ha i d) (hd d j)

private theorem diagonal_data (G : PhysicalGraph) (k : ℕ) :
    (∀ i j, 0 ≤ U G k i j) ∧ (∀ i j, 0 ≤ V G k i j) ∧
    ∀ i, ∑ j, B G k i j ≤ U G k i i := by
  have hy (i j : Dart G) : 0 ≤ Y G i j := by rw [Y_apply]; split <;> norm_num
  have hv := product_nonneg G (product_nonneg G (B_nonneg G k) hy) (B_nonneg G k)
  have hu : U G k = B G k * B G k + V G k := by
    rw [U, V, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
  refine ⟨?_, hv, ?_⟩
  · intro i j
    rw [hu, Matrix.add_apply]
    exact add_nonneg (product_nonneg G (B_nonneg G k) (B_nonneg G k) i j) (hv i j)
  · intro i
    rw [hu, Matrix.add_apply, Matrix.mul_apply]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_) (hv i i)
    have he : B G k j i = B G k i j := congrArg (fun A : Mat G => A i j) (Bt G k)
    rw [he, ← pow_two]
    exact B_sq G k i j

theorem PQ_nonneg (G : PhysicalGraph) (k : ℕ) : 0 ≤ P G k ∧ 0 ≤ Q G k := by
  obtain ⟨_, hv, hd⟩ := diagonal_data G k
  simp only [P, Q, N, trace, diag_apply]
  exact ⟨sub_nonneg.mpr (Finset.sum_le_sum fun i _ => hd i), Finset.sum_nonneg fun i _ => hv i i⟩

/-- Remove one transition from each walk. The diagonal term counts paired
extensions of the same dart. For P we first remove the identical walks. -/
theorem strip (G : PhysicalGraph) (_hmax : ∀ v, G.degree v ≤ 3) (k : ℕ)
    (hjoin : trace (Y G * U G k) = Q G k + C G k)
    (hclose : trace (Y G * V G k) = C G k)
    (hcols : ∀ i j : Dart G, (0 ≤ ∑ d, M G d i) ∧ (∑ d, M G d i) ≤ 2 ∧
      ((M G)ᵀ * M G) i j ≤ Y G i j + (if i = j then ∑ d, M G d i else 0))
    (htot : N G (k+1) = ∑ i, (∑ d, M G d i) * (∑ j, B G k i j)) :
    P G (k+1) ≤ 2 * P G k + (Q G k + C G k) ∧ Q G (k+1) ≤ 2 * Q G k + C G k := by
  have push (X : Mat G) : trace (B G (k+1) * X * B G (k+1)) =
      trace ((M G)ᵀ * M G * (B G k * X * B G k)) := by
    have hs : B G (k+1) = B G k * (M G)ᵀ := by
      rw [← Bt G (k+1), B_succ, Matrix.transpose_mul, Bt]
    rw [show B G (k+1) * X = M G * B G k * X by rw [B_succ], hs, trace_mul_cycle']
    simp only [Matrix.mul_assoc]
  have bound (A : Mat G) (w : Dart G → ℝ) (ha : ∀ i j, 0 ≤ A i j)
      (hw : ∀ i, w i ≤ A i i) :
      trace ((M G)ᵀ * M G * A) - ∑ i, (∑ d, M G d i) * w i ≤
        2 * (trace A - ∑ i, w i) + trace (Y G * A) := by
    simp only [trace, diag_apply, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h : ((M G)ᵀ * M G * A) i i ≤ (Y G * A) i i + (∑ d, M G d i) * A i i := by
      calc
        _ ≤ ∑ j, (Y G i j + (if i = j then ∑ d, M G d i else 0)) * A j i := by
          rw [Matrix.mul_apply]
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcols i j).2.2 (ha j i)
        _ = _ := by simp [Matrix.mul_apply, add_mul, ite_mul, Finset.sum_add_distrib]
    linarith only [h, mul_le_mul_of_nonneg_right (hcols i i).2.1 (sub_nonneg.mpr (hw i))]
  obtain ⟨hU, hv, hdiag⟩ := diagonal_data G k
  constructor
  · rw [P, P, ← hjoin, htot, U, push]
    exact bound (U G k) (fun i => ∑ j, B G k i j) hU hdiag
  · rw [Q, Q, ← hclose, V, push]
    simpa only [mul_zero, Finset.sum_const_zero, sub_zero] using
      bound (V G k) (fun _ => 0) hv (fun i => hv i i)

end Walk

namespace Walk

private def denom (k : ℕ) : ℝ := 4 * ((k:ℝ) + 1) * 4^(k+1)

/-- Stripping one end costs a factor of at most 3/2 in the weighted sum. -/
private theorem one_end (A B : ℕ → ℝ) (K : ℕ) (ha : ∀ k, 0 ≤ A k) (hb : ∀ k, 0 ≤ B k)
    (h0 : A 0 = 0) (hs : ∀ k, A (k+1) ≤ 2 * A k + B k) :
    (∑ k ∈ Finset.range K, (A k + B k) / denom k) ≤
      (3/2:ℝ) * ∑ k ∈ Finset.range K, B k / denom k := by
  have hd (k) : 0 < denom k := by unfold denom; positivity
  -- Retain the last term so the induction telescopes.
  have bound : 2 * (∑ k ∈ Finset.range K, A k / denom k) + 4 * (A K / denom K) ≤
      ∑ k ∈ Finset.range K, B k / denom k := by
    induction K with
    | zero => simp [h0]
    | succ k ih =>
      have grow : 4 * denom k ≤ denom (k+1) := by
        unfold denom
        rw [pow_succ (4:ℝ) (k+1), Nat.cast_add, Nat.cast_one]
        linarith only [show 0 ≤ (4:ℝ)^(k+1) by positivity]
      have step : 4 * (A (k+1) / denom (k+1)) ≤ (2 * A k + B k) / denom k := by
        rw [← mul_div_assoc, div_le_div_iff₀ (hd _) (hd _)]
        have h : 0 ≤ 2 * A k + B k := add_nonneg (mul_nonneg (by norm_num) (ha k)) (hb k)
        linarith only [mul_le_mul_of_nonneg_right (hs k) (hd k).le,
          mul_le_mul_of_nonneg_left grow h]
      rw [add_div, mul_div_assoc] at step
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [ih, step]
  simp only [add_div, Finset.sum_add_distrib]
  linarith only [bound, div_nonneg (ha K) (hd K).le]

/-- Apply the one-end estimate at both ends of a pair of walks. -/
theorem tail_sum (P Q C : ℕ → ℝ) (K : ℕ) (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (hc : ∀ i, 0 ≤ C i) (hi : P 0 = 0 ∧ Q 0 = 0)
    (hstep : ∀ k, P (k+1) ≤ 2 * P k + (Q k + C k) ∧ Q (k+1) ≤ 2 * Q k + C k) :
    (∑ k ∈ Finset.range K, (P k + Q k + C k) / (4 * ((k:ℝ)+1) * 4^(k+1))) ≤
      (9/4:ℝ) * ∑ k ∈ Finset.range K, C k / (4 * ((k:ℝ)+1) * 4^(k+1)) := by
  have h₁ := one_end P (fun k => Q k + C k) K hp
    (fun k => add_nonneg (hq k) (hc k)) hi.1 (fun k => (hstep k).1)
  have h₂ := one_end Q C K hq hc hi.2 (fun k => (hstep k).2)
  simp only [denom, add_assoc] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

end Walk

namespace Walk

/-- The degree deficit and the diagonal pairs together cost less than one percent. -/
theorem pair_bound (n d N A : ℝ) (k : ℕ) (hn : 0 < n) (_hd : 0 ≤ d)
    (hlo : (3*n - ((k:ℝ)+1)*d) * 2^k ≤ N) (hhi : N ≤ 3*n*2^k)
    (hep : N^2 ≤ n^2 * (A + N)) (hmain : d * ((k:ℝ)+1) / n ≤ 1/200)
    (herr : 3*n/2^(k+1) ≤ 1/200) :
    (99/100 : ℝ) * (9/4) * 4^(k+1) ≤ A := by
  have lo : 599/200 * n * 2^k ≤ N := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hlo
    linarith only [(div_le_iff₀ hn).mp hmain]
  have hi : N ≤ ((2:ℝ)^k)^2 / 100 := by
    rw [pow_succ, div_le_iff₀ (by positivity)] at herr
    linarith only [hhi, mul_le_mul_of_nonneg_right herr (show 0 ≤ (2:ℝ)^k by positivity)]
  have hfour : (4:ℝ)^(k+1) = (2^k)^2 * 4 := by
    rw [pow_succ, ← pow_mul, Nat.mul_comm k, pow_mul]
    norm_num
  rw [hfour]
  apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  linarith only [hep, pow_le_pow_left₀ (by positivity) lo 2,
    mul_le_mul_of_nonneg_left hi (sq_nonneg n), sq_nonneg (n*2^k)]

end Walk

section Sums
open Nonbacktracking Proof Finset

/-- The even lengths used by the walk pairs are a subset of the trace sum. -/
theorem trace_range (G : PhysicalGraph) (K : ℕ) :
    (∑ k ∈ range K, (closedRunCount G (2*(k+1)) : ℝ) / (4 * ((k:ℝ)+1) * 4^(k+1))) ≤
      nonbacktrackingTraceMass (G := G) (2*K) := by
  let f (k : ℕ) := 2 * (k+1)
  let w (t : ℕ) := (closedRunCount G t : ℝ) / (2 * (t:ℝ) * 2^t)
  have hinj : Function.Injective f := by
    intro i j h
    unfold f at h
    omega
  calc
    _ = ∑ t ∈ (range K).image f, w t := by
      rw [sum_image hinj.injOn]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [w, f]
      rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
      push_cast
      ring
    _ ≤ _ := by
      unfold nonbacktrackingTraceMass
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
        have := mem_range.mp hk
        unfold f
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro t _ _
        change 0 ≤ (closedRunCount G t : ℝ) / (2 * (t:ℝ) * 2^t)
        positivity

/-- The mean reciprocal on a half block is at least the reciprocal of its mean. -/
private theorem half_block (a b : ℕ) (ha : 0 < a) (hab : a < b) (c : ℝ)
    (hc : c * ((a:ℝ) + b - 1) ≤ 2 * ((b:ℝ) - a)) :
    c ≤ ∑ k ∈ Ico a b, (1:ℝ) / k := by
  have hp : ∀ k ∈ Ico a b, 0 < (k:ℝ) := fun k hk =>
    Nat.cast_pos.mpr (ha.trans_le (mem_Ico.mp hk).1)
  have cs := sq_sum_div_le_sum_sq_div _ (fun _ => (1:ℝ)) hp
  simp only [sum_const, nsmul_eq_mul, mul_one, one_pow, Nat.card_Ico, Nat.cast_sub hab.le] at cs
  refine le_trans ((le_div_iff₀ (sum_pos hp ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩)).mpr ?_) cs
  have mean : 2 * (∑ k ∈ Ico a b, (k:ℝ)) = ((b:ℝ) - a) * (a + b - 1) := by
    have hf := sum_Ico_reflect (fun k : ℕ => (k:ℝ)) a (m := b) (n := a+b-1) (by omega)
    rw [show a+b-1+1-b = a by omega, show a+b-1+1-a = b by omega] at hf
    dsimp only at hf
    rw [two_mul]
    nth_rw 2 [← hf]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _k ∈ Ico a b, ((a:ℝ) + b - 1) := by
        refine sum_congr rfl fun k hk => ?_
        have := (mem_Ico.mp hk).2
        rw [Nat.cast_sub (show k ≤ a+b-1 by omega), Nat.cast_sub (show 1 ≤ a+b by omega),
          Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab.le]
  have h : 0 ≤ (b:ℝ) - a := sub_nonneg.mpr (Nat.cast_le.mpr hab.le)
  linarith only [congrArg (fun x => c*x) mean, mul_le_mul_of_nonneg_left hc h]

/-- Six dyadic blocks, splitting each at its rounded-down midpoint. -/
theorem six_blocks (s : ℕ) (hs : 26000 ≤ s) :
    (41/10 : ℝ) ≤ ∑ k ∈ Finset.Icc (3*s) (192*s), (1:ℝ)/k := by
  have block (u : ℕ) (hu : 26000 ≤ u) : (41/60:ℝ) ≤ ∑ k ∈ Ico u (2*u), (1:ℝ)/k := by
    have h : (26000:ℝ) ≤ u := by exact_mod_cast hu
    have h₁ : (u:ℝ) ≤ 2 * ↑(u/2) + 1 := by exact_mod_cast (show u ≤ 2*(u/2)+1 by omega)
    have h₂ : 2 * (↑(u/2):ℝ) ≤ u := by exact_mod_cast (show 2*(u/2) ≤ u by omega)
    rw [← sum_Ico_consecutive _ (show u ≤ u + u/2 by omega) (by omega)]
    refine le_trans (b := (399/1000 : ℝ) + 2/7) (by norm_num) (add_le_add ?_ ?_)
    · apply half_block _ _ (by omega) (by omega)
      push_cast
      linarith
    · apply half_block _ _ (by omega) (by omega)
      push_cast
      linarith
  have blocks (n : ℕ) : n * (41/60:ℝ) ≤ ∑ k ∈ Ico (3*s) (2^n*(3*s)), (1:ℝ)/k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : 3*s ≤ 2^n*(3*s) := Nat.le_mul_of_pos_left _ (by positivity)
      rw [pow_succ', mul_assoc, ← sum_Ico_consecutive _ h (by omega), Nat.cast_succ,
        add_mul, one_mul]
      exact add_le_add ih (block _ (by omega))
  have h := blocks 6
  rw [show 2^6*(3*s) = 192*s by ring] at h
  have sub : Ico (3*s) (192*s) ⊆ Icc (3*s) (192*s) := fun k hk =>
    mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩
  exact le_trans (by norm_num) (h.trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity))

end Sums

/-! # From endpoint pairs to closed walks

The matrices in this argument count walks of length k+1. The quantities
P, Q, C partition the pairs of different walks with the same endpoints.
P counts pairs sharing the first edge. Of the others, Q counts those
sharing the last edge and C counts those that close without a reversal.
-/

namespace Walk
open Finset Nonbacktracking

/-- Each of the two common ends costs a factor of at most 3/2. -/
theorem pairs (G : PhysicalGraph) (hmax : ∀ v, G.degree v ≤ 3) (hn : 0 < G.vertexCount)
    (m K : ℕ) (hm : 0 < m)
    (hmain : degreeDeficit G * (K:ℝ) / G.vertexCount ≤ 1/200)
    (herr : 3 * (G.vertexCount:ℝ) / 2^m ≤ 1/200) :
    (99/400:ℝ) * (∑ k ∈ Icc m K, (1:ℝ)/k) ≤ nonbacktrackingTraceMass (G:=G) (2*K) := by
  have hn' : (0:ℝ) < G.vertexCount := by exact_mod_cast hn
  have hd := degreeDeficit_nonneg G hmax
  have hc (k) : 0 ≤ C G k := Nat.cast_nonneg _
  have hs := tail_sum (P G) (Q G) (C G) K (fun k => (PQ_nonneg G k).1)
    (fun k => (PQ_nonneg G k).2) hc (init G) (fun k =>
      strip G hmax k (trace_join G k) (trace_close G k) (columns G hmax) (total_succ G k))
  let f (k : ℕ) := (P G k + Q G k + C G k) / (4 * ((k:ℝ)+1) * 4^(k+1))
  have hsub : (Icc m K).image (fun l => l-1) ⊆ range K := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (by have := mem_Icc.mp hl; omega)
  have hinj : Set.InjOn (fun l : ℕ => l-1) ↑(Icc m K) := by
    intro i hi j hj he
    have := mem_Icc.mp hi
    have := mem_Icc.mp hj
    dsimp at he
    omega
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 9/4)
  refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_left (trace_range G K) (by norm_num)))
  have hsum : ∑ k ∈ (Icc m K).image (fun l => l-1), f k ≤ ∑ k ∈ range K, f k := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
    obtain ⟨hp, hq⟩ := PQ_nonneg G k
    exact div_nonneg (add_nonneg (add_nonneg hp hq) (hc k)) (by positivity)
  refine le_trans ?_ hsum
  rw [sum_image hinj, ← mul_assoc, Finset.mul_sum]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨hml, hlK⟩ := mem_Icc.mp hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  have hN := walk_count G hmax (col_sum G) (total_succ G) k
  have hlo := pair_bound _ _ _ _ k hn' hd hN.1 hN.2 (endpoint_bound G k (trace_join G k))
    (le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (k:ℝ)+1 ≤ K by exact_mod_cast hlK) hd) hn'.le) hmain)
    (le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hml)) herr)
  change _ ≤ f k
  unfold f
  push_cast
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hlo
  field_simp
  ring

end Walk

section Supply
open Nonbacktracking Proof

/-- The interval from 3s to 192s supplies enough simple-cycle mass. -/
theorem supply (G : PhysicalGraph) (s : ℕ) (hs : 26000 ≤ s)
    (hb : 7000*s ≤ 2^((s-1)/800)) (hmax : ∀ v, G.degree v ≤ 3)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph (2*s))
    (hv : 0 < G.vertexCount) (hhi : G.vertexCount ≤ 2^(5*(s/2)+6))
    (hd : degreeDeficit G * (2:ℝ)^(s/10) ≤ G.vertexCount) :
    (1001/1000 : ℝ) < ∑ ell ∈ Finset.Icc 1 (384*s), SimpleRunWeight.cycleWordMassAtLength G ell := by
  have hs' : 0 < s := by omega
  have hv' : (0:ℝ) < G.vertexCount := by exact_mod_cast hv
  have hscale : 38400 * (s:ℝ) ≤ 2 ^ (s/10) := by
    have h := Nat.mul_le_mul_left 8 hb
    rw [show 8 = 2 ^ 3 by decide, ← pow_add] at h
    have h' := h.trans (Nat.pow_le_pow_right (by decide) (show 3 + (s-1)/800 ≤ s/10 by omega))
    exact_mod_cast (show 38400 * s ≤ 2 ^ (s/10) by omega)
  have budget := (mul_le_mul_of_nonneg_left hscale (degreeDeficit_nonneg G hmax)).trans hd
  have hmain : degreeDeficit G * ((192*s : ℕ) : ℝ) / G.vertexCount ≤ 1 / 200 := by
    rw [div_le_div_iff₀ hv' (by norm_num)]
    push_cast
    linarith only [budget]
  have herr : 3 * (G.vertexCount : ℝ) / 2 ^ (3*s) ≤ 1 / 200 := by
    have h := Nat.mul_le_mul_left (2^10) hhi
    rw [← pow_add] at h
    have h' := h.trans (Nat.pow_le_pow_right (by decide) (show 10 + (5*(s/2)+6) ≤ 3*s by omega))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show 3 * G.vertexCount * 200 ≤ 1 * 2 ^ (3*s) by omega)
  have hcollision : (9/4 : ℝ) * ((2*(192*s) : ℕ) : ℝ)^2 * (1/2 : ℝ)^s ≤ 1/100 := by
    have h := pow_le_pow_left₀ (by positivity) hscale 2
    rw [← pow_mul] at h
    have h' := h.trans (pow_le_pow_right₀ (by norm_num) (show s/10 * 2 ≤ s by omega))
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith only [h', sq_nonneg (s:ℝ)]
  have trace := Walk.pairs G hmax hv (3*s) (192*s) (by omega) hmain herr
  have cycles := TraceCycleMass.cycleWordMass_sum_ge_one_sub_collisionError_of_max_degree
    G (2*(192*s)) s (2*s) hmax hg le_rfl hs'
  have hmass : 0 ≤ nonbacktrackingTraceMass (G := G) (2*(192*s)) := by
    unfold nonbacktrackingTraceMass
    positivity
  have h := (mul_le_mul_of_nonneg_right
    (show (99/100:ℝ) ≤ 1 - (9/4:ℝ) * ((2*(192*s):ℕ):ℝ)^2 * (1/2:ℝ)^s by
      linarith only [hcollision]) hmass).trans cycles
  rw [show (2:ℕ)*(192*s) = 384*s by ring] at h trace
  linarith only [h, trace, six_blocks s hs]

end Supply
end Erdos1016.Strong
