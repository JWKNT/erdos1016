module

public import Erdos1016.Pancyclic.Core.Construction
public import Erdos1016.Pancyclic.Core.Square
public import Erdos1016.Pancyclic.Core.Forest

@[expose] public section

/-! # One binary choice per tower level -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Strong

section Grow

/-- Charge the cycle added at rank `i` to the preceding induction bound.
Keeping just the last saving absorbs the cost of all ranks below `R`. -/
theorem grow (G : PhysicalGraph) (L R : ℕ) (c : ℝ) (hR : 512 ≤ R) (hc : 0 ≤ c)
    (hL : G.InitialCoverage L) (hbig : 2^(3*R) < L) (hcr : 1 ≤ c * 2^(R/2))
    (ih : ∀ (H : PhysicalGraph) (l : ℕ), H.InitialCoverage l → R ≤ H.cycleRank →
      (l : ℝ) + 1 + 2^(H.cycleRank / 2) ≤ c * 2 ^ H.cycleRank) :
    ∃ W : Finset G.Edge, 3*R ≤ G.restrictedCycleRank W ∧ (W.card : ℝ) + 16 ≤ c * 2^(3*R) := by
  have h3 := Nat.lt_two_pow_self (n := 3 * R)
  obtain ⟨T⟩ := Direct.greedy G L (by omega) hL
  have small (s t : ℕ) (hs : 16 ≤ s) (ht : t ≤ s) (hf : t ≤ T.f) :
      (T.H t).card ≤ 2 ^ s := by
    have aux : 24 * s + 1 ≤ 2 ^ s := by
      clear ht
      induction s, hs using Nat.le_induction with
      | base => decide
      | succ i hi hi' => rw [pow_succ]; omega
    have h := T.M_bound hf
    unfold Direct.Trace.M at h
    have : 2 ^ t ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) ht
    omega
  have hf : 3 * R < T.f := lt_of_not_ge fun h =>
    not_le_of_gt hbig (T.final.trans (small _ _ (by omega) h le_rfl))
  refine ⟨T.H (3 * R), ?_, ?_⟩
  · rcases T.step _ hf with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have pay (s : ℕ) (hs : R ≤ s) : (2 : ℝ) ^ (s / 2) ≤ c * 2 ^ s := by
    calc
      _ ≤ c * 2 ^ (R / 2) * 2 ^ (s / 2) := le_mul_of_one_le_left (by positivity) hcr
      _ ≤ c * 2 ^ s := by
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hc
  have budget (s : ℕ) (hs : R ≤ s) (ht : s ≤ 3 * R) :
      ((T.H s).card : ℝ) + 2 ^ ((s - 1) / 2) ≤ 2 ^ R + c * 2 ^ s := by
    induction s, hs using Nat.le_induction with
    | base =>
      apply add_le_add
      · exact_mod_cast small R R (by omega) le_rfl (by omega)
      · exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) (pay R le_rfl)
    | succ i hi prev =>
      specialize prev (by omega)
      have h0 : (0 : ℝ) ≤ 2 ^ ((i - 1) / 2) := by positivity
      rw [Nat.add_sub_cancel, pow_succ]
      rcases T.step i (by omega) with ⟨_, he⟩ | ⟨hr, C, he, hp⟩
      · rw [he]
        linarith [pay i hi]
      have hcov := ShortProof.initialCoverage_of_prefix G _ _ hp
      have hl := ih _ _ hcov (by rw [G.restrictPhysical_cycleRank, hr]; exact hi)
      rw [G.restrictPhysical_cycleRank, hr] at hl
      have hlen : (G.wordLength C.1 : ℝ) ≤ ((G.wordLength C.1 - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show G.wordLength C.1 ≤ G.wordLength C.1 - 1 + 1 by omega)
      have he' : ((T.H (i + 1)).card : ℝ) ≤ (T.H i).card + (G.wordLength C.1 : ℝ) := by
        rw [he]
        exact_mod_cast (Finset.card_union_le (T.H i) (G.edgeSupport C.1))
      linarith
  have h16 : (16 : ℝ) ≤ 2 ^ R :=
    (show (16 : ℝ) ≤ 2 ^ (4 : ℕ) by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hsave : (2 : ℝ) ^ (R + 1) ≤ 2 ^ ((3 * R - 1) / 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hsave
  linarith [budget (3 * R) (by omega) le_rfl]

end Grow

section RecursionScale
open Extremal

theorem threshold_scale (j : ℕ) (hj : 4 ≤ j) :
    512 ≤ expTower j / 128 ∧ 2 * j ≤ expTower j / 128 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [expTower]
  | succ j _ ih =>
    have h := Nat.mul_le_mul_left 2 (succ_le_two_pow (expTower j - 1))
    rw [← pow_succ', Nat.sub_add_cancel (by omega)] at h
    rw [expTower]
    omega

/-- The next rank threshold leaves room for the full witness on the previous scale. -/
theorem recursion_scale {j r : ℕ} (hj : 4 ≤ j) (hr : expTower (j+1) / 128 ≤ r) :
    ∃ s : ℕ, 26000 ≤ s ∧ 2 ^ (5 * (s / 2)) ≤ r ∧ r < 2 ^ (5 * (s / 2) + 5) ∧
      3 * (expTower j / 128) ≤ s / 8 ∧ 6 * (expTower j / 128) + 4 ≤ r := by
  have ht := (threshold_scale j hj).1
  have h : 2 ^ (expTower j - 7) ≤ r := by
    apply le_trans _ hr
    rw [expTower, Nat.le_div_iff_mul_le (by decide), show 128 = (2:ℕ)^7 by decide,
      ← pow_add, Nat.sub_add_cancel (by omega)]
  have hl := Nat.le_log_of_pow_le (by decide) h
  have hr' := Nat.log_le_self 2 r
  refine ⟨2 * (Nat.log 2 r / 5), by omega, ?_, ?_, by omega, by omega⟩
  · exact (Nat.pow_le_pow_right (by decide) (by omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  · exact Nat.lt_pow_of_log_lt (by decide) (by omega)

end RecursionScale

section RecursionCount
open ShortProof

/-- The spare edges in the witness budget pay for the probability error,
the pure lengths, and the next rank's square-root term. -/
theorem recursion_count (G : PhysicalGraph) (L : ℕ) (W : Finset G.Edge) (c : ℝ) (u v : ℕ)
    (hl : G.InitialCoverage L) (hsize : 2 * u + 4 ≤ G.cycleRank)
    (ht : u ≤ G.restrictedCycleRank W) (hu : u ≤ v) (hc : c ≤ 1)
    (hm : (W.card : ℝ) + 16 ≤ c * 2^u)
    (hp : outsideForestProbability G W ≤ 1/2 + 1/(2:ℝ)^v) :
    (L : ℝ) + 1 + 2^(G.cycleRank/2) ≤ (c/2) * 2^G.cycleRank := by
  have hw := hm.trans (mul_le_of_le_one_left (by positivity) hc)
  have he : ((W.card : ℝ) + 1) * (1 / (2:ℝ)^v) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    exact le_trans (by linarith only [hw] : (W.card : ℝ) + 1 ≤ 2^u)
      (pow_le_pow_right₀ (by norm_num) hu)
  have hgap : ((W.card : ℝ) + 1) * outsideForestProbability G W + 1 ≤ c/2 * 2^u - 2 := by
    linarith only [he, hm, mul_le_mul_of_nonneg_left hp (show 0 ≤ (W.card : ℝ) + 1 by positivity)]
  have ht' : ((W.card : ℝ) + 3 + 2^(G.cycleRank/2)) * 2^u ≤ 2 * 2^G.cycleRank := by
    have hpow : (2:ℝ)^u ≤ 2^(G.cycleRank/2) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ (2 * (2:ℝ)^(G.cycleRank/2)) * 2^u :=
        mul_le_mul_of_nonneg_right (by linarith only [hw, hpow]) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  have h := coverageDensity_le_outsideForest G W hl
  rw [coverageDensity, div_mul_eq_mul_div, ← add_div, ← sub_le_iff_le_add, ← sub_div] at h
  have hf := (outsideForestProbability_bounds G W).1
  have h' := h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht))
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h'
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^u by positivity)
  linarith only [h', ht', mul_le_mul_of_nonneg_right hgap
    (show (0:ℝ) ≤ 2^G.cycleRank by positivity)]

end RecursionCount

section Recursion
open Extremal ShortProof

/-- The power saved in the induction absorbs the rounding and counting errors. -/
theorem recursion
    (j : ℕ) (hj : 4 ≤ j) (G : PhysicalGraph) (L : ℕ) (hl : G.InitialCoverage L)
    (hr : expTower j / 128 ≤ G.cycleRank) :
    (L : ℝ) + 1 + 2^(G.cycleRank/2) ≤ (12 / 2 ^ j : ℝ) * 2 ^ G.cycleRank := by
  induction j, hj using Nat.le_induction generalizing G L with
  | base =>
    have h₀ := (threshold_scale 4 le_rfl).1.trans hr
    have hs : 128 * (L : ℝ) ≤ 95 * 2 ^ G.cycleRank + 512 := by exact_mod_cast square G L hl
    have ha : (2 : ℝ) ^ (G.cycleRank / 2 + 8) ≤ 2 ^ G.cycleRank :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hb : (2 : ℝ) ^ (3 : ℕ) ≤ 2 ^ (G.cycleRank / 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at ha
    linarith only [ha, hb, hs]
  | succ j hj ih =>
    let R := expTower j / 128
    obtain ⟨hR, hjR⟩ := threshold_scale j hj
    obtain ⟨s, hs, hlo, hhi, hu, hsize⟩ := recursion_scale hj hr
    rw [pow_succ, div_mul_eq_div_div]
    by_cases hbig : 2^(3*R) < L
    · have hc : 12 / (2 : ℝ) ^ j ≤ 1 := by
        rw [div_le_iff₀ (by positivity), one_mul]
        exact le_trans (by norm_num : (12:ℝ) ≤ 2 ^ (4 : ℕ)) (pow_le_pow_right₀ (by norm_num) hj)
      have hcr : 1 ≤ 12 / (2 : ℝ)^j * 2^(R/2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
        exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega : j ≤ R/2))
          (le_mul_of_one_le_left (by positivity) (by norm_num))
      obtain ⟨W, ht, hm⟩ := grow G L R _ hR (by positivity) hl hbig hcr ih
      have hu' : 3 * R ≤ s/8 + 1 := by omega
      have hw : W.card ≤ 2 ^ (s/8 + 1) := by
        have hW : (W.card : ℝ) ≤ 2^(3*R) := by
          linarith only [hm, mul_le_mul_of_nonneg_right hc (show 0 ≤ (2:ℝ)^(3*R) by positivity)]
        exact_mod_cast hW.trans (pow_le_pow_right₀ (by norm_num) hu')
      exact recursion_count G L W _ _ _ hl (by omega) ht hu' hc hm (forest G W s hs hlo hhi hw)
    · have hL : (L : ℝ) ≤ 2^(G.cycleRank/2) := by
        exact_mod_cast (le_of_not_gt hbig).trans (Nat.pow_le_pow_right (by decide)
          (by omega : 3*R ≤ G.cycleRank/2))
      have hpow : (2 : ℝ)^(G.cycleRank/2) ≤ 2^G.cycleRank / 2^j := by
        rw [le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [show 12 / (2 : ℝ)^j / 2 * 2^G.cycleRank = 6 * (2^G.cycleRank / 2^j) by ring]
      linarith only [hL, hpow, show (1 : ℝ) ≤ 2^(G.cycleRank/2) by exact one_le_pow₀ (by norm_num)]

end Recursion

section Finish
open Extremal Problem1016

private theorem shift (n k : ℕ) (hn : 0 < n) :
    ⌈Real.logb 2 ((n : ℝ) / 2 ^ k)⌉ = ⌈Real.logb 2 (n : ℝ)⌉ - k := by
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Int.ceil_sub_natCast]

/-- Apply the recursion two levels below the order of a minimizing graph. -/
theorem bounds_of_recursion (n : ℕ) (hn : 3 ≤ n)
    (hrec : ∀ (j : ℕ), 4 ≤ j → ∀ (G : PhysicalGraph) (L : ℕ), G.InitialCoverage L →
      expTower j / 128 ≤ G.cycleRank → (L : ℝ) ≤ (12 / 2 ^ j : ℝ) * 2 ^ G.cycleRank) :
    ⌈Real.logb 2 ((n : ℝ) / 96)⌉ + logStar n ≤ (h n : ℤ) ∧
    (h n : ℤ) ≤ ⌈Real.logb 2 ((n : ℝ) / 8)⌉ + logStar n := by
  have hn' : 0 < n := by omega
  constructor
  · obtain ⟨G, hG, he⟩ := Nat.sInf_mem (candidateExcesses_nonempty n)
    let H := physicalOfSimpleGraph G
    have hp := final_isPancyclic_of_isPancyclic G hn hG
    have hc : G.Connected := by
      rw [← physicalOfSimpleGraph_toSimpleGraph G]
      exact hp.1
    have hr : H.cycleRank = h n + 1 :=
      (physicalOfSimpleGraph_rank_eq_excess_add_one G hc hn hG).trans (congrArg (· + 1) he)
    have hcap : n ≤ 2 ^ H.cycleRank + 1 := H.coverage_bound hp.2.2
    rw [← le_sub_iff_add_le, Int.ceil_le]
    push_cast
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_sub (by norm_num),
      Real.rpow_natCast, Real.rpow_natCast, div_le_div_iff₀ (by norm_num) (by positivity)]
    by_cases hu : logStar n ≤ 5
    · rw [hr, pow_succ] at hcap
      have h₃ : n ≤ 3 * 2 ^ h n := by have := Nat.one_le_pow (h n) 2 (by decide); omega
      calc
        _ ≤ (3 * 2 ^ h n : ℝ) * 2 ^ 5 := by
          gcongr
          · exact_mod_cast h₃
          · norm_num
        _ = _ := by ring
    let j := logStar n - 2
    have ht : expTower (j+1) < n := lt_of_not_ge fun h => by
      have := logStar_min_le h
      omega
    rw [expTower] at ht
    have hj : expTower j ≤ H.cycleRank :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have hL := hrec j (by omega) H n hp.2.2 ((Nat.div_le_self _ _).trans hj)
    rw [hr, pow_succ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hL
    rw [show logStar n = j+2 by omega, pow_add]
    linarith only [hL]
  · have hu := Direct.upper n hn
    have hlog := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ))
      (show (1 : ℝ) ≤ n by exact_mod_cast hn')
    have hs := shift n 3 hn'
    norm_num at hs
    rw [hs, ← Int.natCast_ceil_eq_ceil hlog, show ⌈Real.logb 2 (n : ℝ)⌉₊ = Nat.clog 2 n by
      simpa using Real.natCeil_logb_natCast 2 n]
    omega

/-- The two endpoints of Theorem 1 are at most four edges apart. -/
theorem gap (n : ℕ) (hn : 3 ≤ n) :
    ⌈Real.logb 2 ((n : ℝ) / 8)⌉ + logStar n ≤
      ⌈Real.logb 2 ((n : ℝ) / 96)⌉ + logStar n + 4 := by
  have hn' : 0 < n := by omega
  have hu := shift n 3 hn'
  have hl := shift n 7 hn'
  norm_num at hu hl
  have hm := Int.ceil_mono (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show 0 < (n : ℝ) / 128 by positivity) (show (n : ℝ) / 128 ≤ (n : ℝ) / 96 by gcongr; norm_num))
  omega

/-- The earlier five-edge bounds follow by rounding the two endpoints. -/
theorem pancyclic_bounds_of_strong (n : ℕ) (hn : 3 ≤ n)
    (hs : ⌈Real.logb 2 ((n : ℝ) / 96)⌉ + logStar n ≤ (h n : ℤ) ∧
      (h n : ℤ) ≤ ⌈Real.logb 2 ((n : ℝ) / 8)⌉ + logStar n) :
    ⌈Real.logb 2 (n : ℝ)⌉ + logStar n - 8 ≤ (h n : ℤ) ∧
    (h n : ℤ) ≤ ⌈Real.logb 2 (n : ℝ)⌉ + logStar n - 3 := by
  have hu := shift n 3 (by omega)
  have hl := gap n hn
  norm_num at hu
  omega

end Finish

end Erdos1016.Strong
