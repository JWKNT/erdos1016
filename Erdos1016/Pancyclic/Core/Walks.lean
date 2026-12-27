module

public import Erdos1016.Pancyclic.Supporting.Nonbacktracking.Trace.ClosedRunNormalization
public import Erdos1016.Pancyclic.Supporting.Nonbacktracking.Spectrum.DeficitSpectralBound

@[expose] public section

/-! # Ordered pairs of walks with common endpoints -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Strong

namespace Walk
open Nonbacktracking Matrix

/- The rows of T indicate the tail of each dart. R reverses a dart.
Y permits a change of dart at the same tail. B counts walks with
the last dart reversed, so both indices point into the walk. Its
symmetry expresses reversal of a walk. -/
abbrev Mat (G : PhysicalGraph) := Matrix (Dart G) (Dart G) ℝ
abbrev M (G : PhysicalGraph) : Mat G := matrix G
def R (G : PhysicalGraph) : Mat G := Matrix.of fun i j => if reverse G i = j then 1 else 0
def T (G : PhysicalGraph) : Matrix (Dart G) G.Vertex ℝ :=
  Matrix.of fun i v => if tail G i = v then 1 else 0
def Y (G : PhysicalGraph) : Mat G := R G * M G
def B (G : PhysicalGraph) (k : ℕ) : Mat G := (M G)^k * R G

/- U pairs walks at their last vertex. V requires distinct last edges.
Taking the trace identifies the first darts. P also removes identical
pairs. The remaining pairs that differ at both ends give C. -/
def U (G : PhysicalGraph) (k : ℕ) := B G k * (1 + Y G) * B G k
def V (G : PhysicalGraph) (k : ℕ) := B G k * Y G * B G k
def N (G : PhysicalGraph) (k : ℕ) : ℝ := ∑ i, ∑ j, B G k i j
def P (G : PhysicalGraph) (k : ℕ) := trace (U G k) - N G k
def Q (G : PhysicalGraph) (k : ℕ) := trace (V G k)
def C (G : PhysicalGraph) (k : ℕ) := (closedRunCount G (2*(k+1)) : ℝ)

variable (G : PhysicalGraph)

theorem R_mul (A : Mat G) (i j : Dart G) : (R G * A) i j = A (reverse G i) j := by
  simp [R, Matrix.mul_apply]

theorem mul_R (A : Mat G) (i j : Dart G) : (A * R G) i j = A i (reverse G j) := by
  have h (d : Dart G) : reverse G d = j ↔ d = reverse G j := by
    constructor
    · intro he; rw [← he, reverse_reverse]
    · intro he; rw [he, reverse_reverse]
  simp [R, Matrix.mul_apply, h]

theorem Y_apply (i j : Dart G) :
    Y G i j = if tail G i = tail G j ∧ i ≠ j then 1 else 0 := by
  rw [Y, R_mul]
  simp [M, matrix, Next, ne_comm]

theorem TT : T G * (T G)ᵀ = 1 + Y G := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [T, Matrix.mul_apply, Y_apply]
  simp [T, Matrix.mul_apply, Matrix.one_apply, Y_apply, h, eq_comm]

theorem RR : R G * R G = 1 := by
  ext i j
  rw [R_mul]
  simp [R, Matrix.one_apply]

theorem Mt : (M G)ᵀ = R G * M G * R G := by
  ext i j
  rw [mul_R, R_mul, Matrix.transpose_apply]
  by_cases h : Next G j i
  · simp [M, matrix, h, (next_reverse G j i).mp h]
  · simp [M, matrix, h, mt (next_reverse G j i).mpr h]

theorem B_zero : B G 0 = R G := by simp [B]

theorem B_succ (k : ℕ) : B G (k+1) = M G * B G k := by
  simp only [B, pow_succ', Matrix.mul_assoc]

theorem Bt (k : ℕ) : (B G k)ᵀ = B G k := by
  induction k with
  | zero =>
    rw [B_zero]
    ext i j
    have h : reverse G j = i ↔ reverse G i = j := by
      constructor <;> intro he <;> rw [← he] <;> simp
    simp [R, h]
  | succ k ih =>
    rw [B_succ, Matrix.transpose_mul, ih, Mt]
    unfold B
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc ((M G)^k) (R G) (R G),
      RR, Matrix.mul_one, ← pow_succ, pow_succ', Matrix.mul_assoc]

theorem B_nonneg (k : ℕ) (i j : Dart G) : 0 ≤ B G k i j := by
  rw [B, mul_R, ← card_run_cast]
  positivity

theorem B_sq (k : ℕ) (i j : Dart G) : B G k i j ≤ (B G k i j)^2 := by
  rw [B, mul_R, ← card_run_cast]
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _

end Walk

namespace Walk
open Nonbacktracking Matrix

variable (G : PhysicalGraph)

private lemma sum_Y (i : Dart G) : (∑ d, Y G d i) = ∑ d, M G d i := by
  simp_rw [Y, R_mul]
  exact (reverseEquiv G).sum_comp (fun d => M G d i)

theorem col_sum (i : Dart G) :
    (∑ d, M G d i) = (G.degree (tail G i) : ℝ) - 1 := by
  rw [← sum_Y, ← outgoing_one, outgoing]
  have he (d : Dart G) : Y G d i =
      (if tail G d = tail G i then 1 else 0) - (if d = i then 1 else 0) := by
    by_cases h : d = i <;> simp [Y_apply, h]
  simp_rw [he]
  simp [Finset.sum_sub_distrib]

/-- Distinct darts with the same tail have at most one common predecessor. -/
theorem columns (hmax : ∀ v, G.degree v ≤ 3) (i j : Dart G) :
    (0 ≤ ∑ d, M G d i) ∧ (∑ d, M G d i) ≤ 2 ∧
    ((M G)ᵀ * M G) i j ≤ Y G i j + (if i = j then ∑ d, M G d i else 0) := by
  have hb : (∑ d, M G d i) ≤ 2 := by
    rw [col_sum]
    have h : (G.degree (tail G i) : ℝ) ≤ 3 := by exact_mod_cast hmax _
    linarith
  refine ⟨Finset.sum_nonneg fun _ _ => by unfold M matrix; split <;> norm_num, hb, ?_⟩
  rw [show (M G)ᵀ * M G = Y G * Y G by rw [Mt, Y, Matrix.mul_assoc (R G * M G)],
    Matrix.mul_apply]
  by_cases ht : tail G i = tail G j
  · have he (d : Dart G) : Y G i d * Y G d j = Y G d i - (if d = j then Y G j i else 0) := by
      rw [show Y G i d = Y G d i by simp [Y_apply, eq_comm, ne_comm]]
      by_cases h : d = j
      · subst d; simp [Y_apply]
      rw [if_neg h, sub_zero]
      by_cases hd : tail G d = tail G i
      · rw [Y_apply G d j, if_pos ⟨hd.trans ht, h⟩, mul_one]
      · rw [Y_apply G d i, if_neg (fun hh => hd hh.1), zero_mul]
    simp_rw [he]
    rw [Finset.sum_sub_distrib, sum_Y, show (∑ d, if d = j then Y G j i else 0) = Y G j i by simp]
    by_cases hij : i = j
    · subst j; simp [Y_apply]
    rw [if_neg hij, Y_apply G i j, Y_apply G j i, if_pos ⟨ht.symm, Ne.symm hij⟩,
      if_pos ⟨ht, hij⟩]
    linarith
  · have hij : i ≠ j := fun h => ht (congrArg (tail G) h)
    rw [if_neg hij, Y_apply G i j, if_neg (fun h => ht h.1), add_zero]
    exact le_of_eq (Finset.sum_eq_zero fun d _ => by
      by_cases hd : tail G i = tail G d
      · rw [Y_apply G d j, if_neg (fun h => ht (hd.trans h.1)), mul_zero]
      · rw [Y_apply G i d, if_neg (fun h => hd h.1), zero_mul])

theorem total_succ (k : ℕ) :
    N G (k+1) = ∑ i, (∑ d, M G d i) * (∑ j, B G k i j) := by
  rw [N, B_succ]
  simp_rw [Matrix.mul_apply]
  conv_lhs => enter [2, d]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul, Finset.mul_sum]

end Walk

namespace Walk
open Nonbacktracking Matrix

variable (G : PhysicalGraph)

private lemma sum_tail (f : G.Vertex → ℝ) :
    (∑ i, f (tail G i)) = ∑ v, (G.degree v : ℝ) * f v := by
  simp_rw [← outgoing_tail, outgoing]
  rw [Finset.sum_comm]
  simp

private lemma row_bound (hmax : ∀ v, G.degree v ≤ 3) (k : ℕ) (i : Dart G) :
    (∑ j, B G k i j) ≤ 2 ^ k := by
  simp_rw [B, mul_R]
  refine ((reverseEquiv G).sum_comp (fun j => ((M G) ^ k) i j)).le.trans ?_
  simp_rw [M, ← card_run_cast]
  exact_mod_cast Proof.WalkPrefix.runCount_le_of_max_degree G hmax k i

private lemma dart_loss (hmax : ∀ v, G.degree v ≤ 3) :
    (∑ i, (3 - (G.degree (tail G i) : ℝ))) ≤ 2 * degreeDeficit G := by
  rw [sum_tail G (fun v => 3 - (G.degree v : ℝ)), degreeDeficit, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rcases (hmax v).eq_or_lt with h | h
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show G.degree v ≤ 2 by omega))
      (sub_nonneg.mpr (by exact_mod_cast hmax v))

/-- A missing continuation loses at most `2^k` walks. Each deficient
vertex has at most two departing darts to which we charge this loss. -/
theorem walk_count (hmax : ∀ v, G.degree v ≤ 3)
    (hcol : ∀ i, (∑ d, M G d i) = (G.degree (tail G i) : ℝ) - 1)
    (htot : ∀ k, N G (k+1) = ∑ i, (∑ d, M G d i) * (∑ j, B G k i j)) (k : ℕ) :
    (3 * (G.vertexCount : ℝ) - (k+1 : ℝ) * degreeDeficit G) * 2^k ≤ N G k ∧
      N G k ≤ 3 * (G.vertexCount : ℝ) * 2^k := by
  have start : (∑ _ : Dart G, (1 : ℝ)) = 3 * (G.vertexCount : ℝ) - degreeDeficit G := by
    rw [sum_tail G (fun _ => 1), degreeDeficit, Finset.sum_sub_distrib]
    simp [PhysicalGraph.Vertex]
    ring
  have hd : 0 ≤ degreeDeficit G :=
    Finset.sum_nonneg fun v _ => sub_nonneg.mpr (by exact_mod_cast hmax v)
  constructor
  · induction k with
    | zero => simpa [N, B_zero, R] using start.ge
    | succ k ih =>
      have loss : 2 * N G k - N G (k+1) ≤ 2 * degreeDeficit G * 2^k := by
        rw [htot, N, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (dart_loss G hmax) (by positivity))
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [hcol, ← sub_mul, show 2 - ((G.degree (tail G i) : ℝ) - 1) =
          3 - G.degree (tail G i) by ring]
        exact mul_le_mul_of_nonneg_left (row_bound G hmax k i)
          (sub_nonneg.mpr (by exact_mod_cast hmax _))
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih, loss]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (start.le.trans (sub_le_self _ hd)) (by positivity))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by simpa using row_bound G hmax k i

end Walk

namespace Walk
open Nonbacktracking Matrix

variable (G : PhysicalGraph) (k : ℕ)

private theorem split_U : U G k = B G k * B G k + V G k := by
  rw [U, V, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]

private theorem trace_fold : trace (Y G * (B G k * B G k)) = Q G k := by
  rw [Q, V, ← Matrix.mul_assoc, trace_mul_cycle]

/-- Rotating the product pairs each half with its closing turn. -/
theorem trace_close : trace (Y G * V G k) = C G k := by
  have turn : B G k * Y G = M G ^ (k+1) := by
    rw [B, Y, ← Matrix.mul_assoc, Matrix.mul_assoc ((M G)^k), RR, Matrix.mul_one, pow_succ]
  rw [V, ← Matrix.mul_assoc, trace_mul_cycle, turn, ← pow_add, ← two_mul]
  exact trace_pow_eq_closedRunCount G _

theorem trace_join : trace (Y G * U G k) = Q G k + C G k := by
  rw [split_U, Matrix.mul_add, trace_add, trace_fold, trace_close]

theorem init : P G 0 = 0 ∧ Q G 0 = 0 := by
  have h : Q G 0 = 0 := by
    rw [← trace_fold, B_zero, RR, Matrix.mul_one]
    simp [Matrix.trace, Y_apply]
  refine ⟨?_, h⟩
  rw [P, split_U, trace_add, show trace (V G 0) = 0 from h, add_zero, N, B_zero, RR, trace_one]
  simp [R]

end Walk

namespace Walk
open Nonbacktracking Matrix

/-- Grouping walks by their two endpoint vertices preserves the total. -/
private theorem endpoint_total (G : PhysicalGraph) (k : ℕ) :
    (∑ v, ∑ w, ((T G)ᵀ * B G k * T G) v w) = N G k := by
  have row (A : Matrix G.Vertex (Dart G) ℝ) (v : G.Vertex) :
      (∑ w, (A * T G) v w) = ∑ j, A v j := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [T, mul_ite]
  simp_rw [row]
  erw [Finset.sum_comm]
  conv_rhs => erw [N, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply]
  erw [Finset.sum_comm]
  simp [T, ite_mul]

/-- Cauchy--Schwarz for the entries of the symmetric endpoint matrix. -/
private theorem endpoint_sq (G : PhysicalGraph) (W : Matrix G.Vertex G.Vertex ℝ)
    (hs : Wᵀ = W) :
    (∑ v, ∑ w, W v w)^2 ≤ (G.vertexCount : ℝ)^2 * trace (W * W) := by
  have ht : trace (W * W) = ∑ v, ∑ w, W v w ^ 2 := by
    calc
      _ = trace (W * Wᵀ) := by rw [hs]
      _ = _ := by simp [trace, Matrix.mul_apply, sq]
  rw [ht]
  simpa [Fintype.sum_prod_type, PhysicalGraph.Vertex, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : G.Vertex × G.Vertex => (1 : ℝ))
      (fun p => W p.1 p.2)

/-- Distinguish pairs of walks by whether their two endpoint darts agree. -/
theorem endpoint_bound (G : PhysicalGraph) (k : ℕ)
    (h : trace (Y G * U G k) = Q G k + C G k) :
    (N G k)^2 ≤ (G.vertexCount : ℝ)^2 * (P G k + Q G k + C G k + N G k) := by
  let W := (T G)ᵀ * B G k * T G
  have hs : Wᵀ = W := by simp [W, Matrix.transpose_mul, Bt, Matrix.mul_assoc]
  have ht : trace (W * W) = P G k + Q G k + C G k + N G k := by
    calc
      _ = trace ((T G * (T G)ᵀ) * (B G k * (T G * (T G)ᵀ) * B G k)) := by
        unfold W
        rw [Matrix.trace_mul_cycle']
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [TT]
        change trace ((1 + Y G) * U G k) = _
        rw [add_mul, one_mul, trace_add, h, P]
        ring
  rw [← ht, ← endpoint_total]
  exact endpoint_sq G W hs

end Walk

end Erdos1016.Strong
