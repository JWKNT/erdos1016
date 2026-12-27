module

public import Erdos1016.Pancyclic.Core.Regions
public import Erdos1016.Pancyclic.Supporting.PolynomialBound.TwoLinkMoment

@[expose] public section

/-! # An upper bound on the weight of cycles in the interior -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Strong

section MomentError

theorem moment_error (s : ℕ) (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800)) :
    (2:ℝ)^(s/2) * ↑(384*s) * ↑(384*s) * ((3 / 2 : ℝ) * ↑(384*s) * (1 / 2 : ℝ) ^ s) +
      ↑(384*s) * (3 * (2 : ℝ)^(2*(s/32))) * ((3 / 2 : ℝ) * ↑(384*s) * (1 / 2 : ℝ) ^ s) ≤
      1 / 1000 := by
  let m := (s-1)/800
  have hL : (↑(384*s) : ℝ) ≤ 2^m := by
    exact_mod_cast (show 384*s ≤ 2^m by unfold m; omega)
  have hT : (2 : ℝ)^(2*(s/32)) ≤ 2^(s/2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : 1 ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
  have h : (2 : ℝ)^(s/2) * (2^m)^3 * (1 / 2 : ℝ)^s ≤ 1 / 6000 := by
    rw [one_div_pow, ← pow_mul, ← pow_add, mul_one_div, div_le_div_iff₀ (by positivity)
      (by norm_num), one_mul]
    calc
      _ ≤ (2 : ℝ)^(s/2 + m*3) * 2^13 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold m; omega)
  calc
    _ ≤ (2:ℝ)^(s/2) * 2^m * 2^m * (3/2 * 2^m * (1/2)^s) +
        2^m * (3 * 2^(s/2)) * (3/2 * 2^m * (1/2)^s) * 2^m := by
      apply add_le_add
      · gcongr
      · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
        gcongr
    _ ≤ _ := by linarith only [h]

end MomentError

section MomentRows
open Direct FiniteMultiGraph PolynomialBound.TwoLinkMoment Finset

/-- The neighborhoods of one region cover all its two-link partners. -/
theorem moment_rows (G : FiniteMultiGraph) {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (U : ι → Finset G.Vertex) (w : ι → ℝ) (L s : ℕ) (b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b) (hu : BallUpper G s)
    (hlen : ∀ i ∈ A, (U i).card ≤ L)
    (hload : ∀ v, (∑ i ∈ A, if v ∈ U i then w i else 0) ≤ b)
    (hnear : ∀ i ∈ A, ∀ j ∈ A, Disjoint (U i) (U j) →
      Nat.card (SeedPairCorrelation.Links G (U i) (U j)) = 2 →
      ∃ x ∈ U i, ∃ y ∈ U j, Near G ∅ (2*(s/32)) x y) :
    (∑ i ∈ A, ∑ j ∈ A, twoLink G U i j * (w i * w j)) ≤
      (L : ℝ) * (3 * (2:ℝ)^(2*(s/32))) * b * (∑ i ∈ A, w i) := by
  classical
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  let T := A.filter (fun j => twoLink G U i j = 1)
  let H := (U i).biUnion (cloud G ∅ (2*(s/32)))
  have hc : H.card ≤ L * (3 * 2^(2*(s/32))) := calc
    _ ≤ ∑ x ∈ U i, (cloud G ∅ (2*(s/32)) x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ U i, 3 * 2^(2*(s/32)) := sum_le_sum fun x _ => hu x
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (3 * 2^(2*(s/32))) (hlen i hi)
  have hm : (∑ j ∈ T, w j) ≤ H.card * b := by
    apply PackingCover.mass_le_vertex_load T U H w b (fun j _ => hw j)
    · intro j hj
      obtain ⟨hj, h⟩ := mem_filter.mp hj
      obtain ⟨_, hd, hl⟩ := (twoLink_eq_one_iff G U i j).mp h
      obtain ⟨x, hx, y, hy, hxy⟩ := hnear i hi j hj hd hl
      exact ⟨y, mem_inter.mpr ⟨mem_biUnion.mpr ⟨x, hx, mem_cloud.mpr hxy⟩, hy⟩⟩
    · intro v _
      refine le_trans ?_ (hload v)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro j _ _
      exact ite_nonneg (hw j) le_rfl
  calc
    _ = (∑ j ∈ T, w j) * w i := by
      unfold T
      rw [sum_mul, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      rcases twoLink_eq_zero_or_one G U i j with h | h <;> simp [h, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb)) (hw i)

end MomentRows

section Moment

open BoundaryDecay Proof Nonbacktracking FiniteMultiGraph InducedSimpleRealization
open InducedCycleAvoidance SeedFamilyAvoidance SeedPairCorrelation PolynomialBound.TwoLinkMoment

private theorem moment_bound {μ p q R : ℝ} (h : μ ^ 2 - (1 + p) * μ ≤ R)
    (hR : R ≤ q * μ) (he : p + q ≤ 1 / 1000) : μ ≤ 1001 / 1000 := by
  by_contra! hμ
  have hp : 0 < μ := by linarith
  linarith only [h, hR, mul_le_mul_of_nonneg_right he hp.le, mul_pos (sub_pos.mpr hμ) hp]

/-- Avoidance with probability at least half forces small total cycle mass.
The two-link pairs are charged to the neighborhoods of their first cycles. -/
theorem moment (G : FiniteMultiGraph) (P K : Finset G.Vertex) (s : ℕ)
    (hloop : ∀ e ∈ G.internalEdges K, G.src e ≠ G.dst e)
    (hsimple : ∀ e ∈ G.internalEdges K, ∀ f ∈ G.internalEdges K,
      ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
        (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
    (hG : G.toSimpleGraph.Connected) (hc : ∀ v, G.degree v = 3)
    (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800)) (hp : K ⊆ Pᶜ)
    (hmax : ∀ v, (graph G K hloop hsimple).degree v ≤ 3)
    (hg : ShortWalks.GirthGreater (graph G K hloop hsimple).toSimpleGraph (2*s))
    (hlinks : LocalLinks G K s) (hu : BallUpper G s)
    (hq : 1/2 < G.regionForestProbability Pᶜ) :
    (∑ ell ∈ Finset.Icc 1 (384*s),
      SimpleRunWeight.cycleWordMassAtLength (graph G K hloop hsimple) ell) ≤
      (1001/1000 : ℝ) := by
  classical
  let H := graph G K hloop hsimple
  let L := 384*s
  let A := LengthIndexedFamily.family H L
  let U := InducedCycleAvoidance.region G K hloop hsimple
  let z := seed G K hloop hsimple
  have hlen : ∀ i ∈ A, (U i).card ≤ L := by
    intro i hi
    change (cycleRegion G K hloop hsimple (LengthIndexedFamily.cycle H i)).card ≤ L
    rw [cycleRegion_card, LengthIndexedFamily.cycle_length]
    exact ((LengthIndexedFamily.mem_family_iff H L i).mp hi).2
  have hcut (i : LengthIndexedFamily.Index H) : (G.cutEdges (U i)).card ≤ (U i).card :=
    G.cutEdges_card_le_of_two_regular _ _ (cycleSeed_degree G K hloop hsimple _)
      (z i).2 (fun v _ => (hc v).le)
  have hlocal (i : LengthIndexedFamily.Index H) (hi : i ∈ A)
      (j : LengthIndexedFamily.Index H) (hj : j ∈ A) (hd : Disjoint (U i) (U j)) :=
    hlinks (U i) (U j) (cycleRegion_subset G K hloop hsimple _)
      (cycleRegion_subset G K hloop hsimple _) hd (hlen i hi) (hlen j hj) (hcut i) (hcut j)
  have hload := vertex_load_le G K hloop hsimple hmax (2*s) L s hg (by omega) le_rfl
  rw [regionForestProbability_eq_density] at hq
  have hE : G.internalEdges K ⊆ G.internalEdges Pᶜ := by
    intro e he
    simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨hp he.1, hp he.2⟩
  have hzero := hq.le.trans (forest_density_le_avoidance G K hloop hsimple L _ hE)
  have h := twoLink_weight_ge G U z A L ((2:ℝ)^(s/2)) _ hG
    (fun _ _ => cycleSeed_connected G K hloop hsimple _)
    (fun _ _ => cycleSeed_degree G K hloop hsimple _)
    (fun _ _ v _ => (hc v).le)
    (fun _ _ _ _ he => LengthIndexedFamily.cycle_injective H
      (cycleSeed_injective G K hloop hsimple he))
    hlen (by positivity) (by positivity) hload
    (fun i hi j hj _ he => by
      rw [← dyadic_nat]
      apply dyadic_mono
      by_cases h2 : 2 ≤ Nat.card (Links G (U i) (U j))
      · have := (hlocal i hi j hj he.1 h2).1
        omega
      · omega) hzero
  have hR := moment_rows G A U (weight G U z) L s _
    (fun _ => by unfold weight; positivity) (by positivity) hu hlen hload
    (fun i hi j hj hd h2 => (hlocal i hi j hj hd h2.ge).2)
  rw [← LengthIndexedFamily.total_weight]
  simpa only [A, H, L, U, z, weight_eq] using moment_bound h hR (moment_error s hs hb)

end Moment

end Erdos1016.Strong
