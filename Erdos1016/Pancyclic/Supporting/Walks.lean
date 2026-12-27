module

public import Erdos1016.Pancyclic.Supporting.Circuits

@[expose] public section

/-! # Counting nonbacktracking walks by two permutations -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

section Valence

/-- Incidence degree inside a vertex set. -/
def valence (J : FiniteMultiGraph) (V : Finset J.Vertex) (v : J.Vertex) :=
  J.selectedDegree (fun e => if e ∈ J.internalEdges V then 1 else 0) v

end Valence

section Darts

variable (J : FiniteMultiGraph)

/-- The two orientations of a labelled edge remain distinct even on a loop. -/
abbrev Dart := J.Edge × Bool

def tail (d : Dart J) := if d.2 then J.src d.1 else J.dst d.1
def headV (d : Dart J) := if d.2 then J.dst d.1 else J.src d.1
def flipD (d : Dart J) : Dart J := (d.1, !d.2)

def Route (L : ℕ) (p : ℕ → Dart J) : Prop :=
  ∀ t, t < L → headV J (p t) = tail J (p (t+1)) ∧ p (t+1) ≠ flipD J (p t)

def changeBit (U : Submodule F₂ J.EdgeWord) (d e : Dart J) : ℕ :=
  if decide (d.1 ∈ active J U) = decide (e.1 ∈ active J U) then 0 else 1

def Cheap (P : Finset J.Vertex) (U : Submodule F₂ J.EdgeWord)
    (m : ℕ) (p : ℕ → Dart J) : Prop :=
  Route J (116*m) p ∧
  (∀ t, t ≤ 116*m → tail J (p t) ∉ P ∧ headV J (p t) ∉ P) ∧
  ∑ t ∈ Finset.range (116*m), changeBit J U (p t) (p (t+1)) ≤ 97*m

variable (V : Finset J.Vertex)
abbrev CoreDart := {d : Dart J // d.1 ∈ J.internalEdges V}
abbrev Leaving (v : J.Vertex) := {d : CoreDart J V // tail J d.val = v}

def flipCore : Equiv.Perm (CoreDart J V) where
  toFun d := ⟨flipD J d.val, d.property⟩
  invFun d := ⟨flipD J d.val, d.property⟩
  left_inv d := by simp [flipD]
  right_inv d := by simp [flipD]

def forced (f : Bool → Equiv.Perm (CoreDart J V)) (d : CoreDart J V) : ℕ :=
  if f true d = f false d then 1 else 0

def Turns (U : Submodule F₂ J.EdgeWord) (f : Bool → Equiv.Perm (CoreDart J V)) : Prop :=
  (∀ d b, headV J d.val = tail J (f b d).val ∧ (f b d).val ≠ flipD J d.val) ∧
  1000 * (∑ d, forced J V f d) ≤ 22 * Fintype.card (CoreDart J V) ∧
  1000 * (∑ d, ∑ b : Bool, changeBit J U d.val (f b d).val) ≤
    1350 * Fintype.card (CoreDart J V)

theorem leaving_card (v : J.Vertex) :
    Fintype.card (Leaving J V v) = valence J V v := by
  let A := (J.internalEdges V).filter fun e => J.src e = v
  let B := (J.internalEdges V).filter fun e => J.dst e = v
  let g : ↥A ⊕ ↥B → Leaving J V v :=
    Sum.elim (fun e => ⟨⟨(e.val, true), (Finset.mem_filter.mp e.property).1⟩,
      (Finset.mem_filter.mp e.property).2⟩)
      (fun e => ⟨⟨(e.val, false), (Finset.mem_filter.mp e.property).1⟩,
        (Finset.mem_filter.mp e.property).2⟩)
  have h : Function.Bijective g := by
    constructor
    · rintro (a|a) (b|b) h <;> replace h := congrArg (fun d => d.1.1) h <;>
        simp [g] at h ⊢ <;> exact h
    · rintro ⟨⟨⟨e, _ | _⟩, he⟩, h⟩
      · exact ⟨.inr ⟨e, Finset.mem_filter.mpr ⟨he,h⟩⟩, rfl⟩
      · exact ⟨.inl ⟨e, Finset.mem_filter.mpr ⟨he,h⟩⟩, rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective g h), Fintype.card_sum,
    Fintype.card_coe, Fintype.card_coe]
  simp [valence, FiniteMultiGraph.selectedDegree, A, B]

end Darts

section WalkCore
open Finset

theorem valence_count (J : FiniteMultiGraph) (V : Finset J.Vertex) (v : J.Vertex) :
    valence J V v = ((J.internalEdges V).filter fun e => J.src e = v).card +
                    ((J.internalEdges V).filter fun e => J.dst e = v).card := by
  have h : (univ.filter fun e : J.Edge => (if e ∈ J.internalEdges V then (1 : F₂) else 0) ≠ 0)
      = J.internalEdges V := by ext e; simp
  unfold valence FiniteMultiGraph.selectedDegree
  rw [h]

/-- Deleting a vertex of degree at most one preserves the lower bound on edges minus vertices. -/
theorem pruneSurplus (J : FiniteMultiGraph) (W : Finset J.Vertex) :
    ∃ V ⊆ W, (∀ v ∈ V, 2 ≤ valence J V v) ∧
      (J.internalEdges W).card + V.card ≤ (J.internalEdges V).card + W.card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases good : ∀ v ∈ W, 2 ≤ valence J W v
    · exact ⟨W, Subset.rfl, good, le_rfl⟩
    push_neg at good
    obtain ⟨v,hv,hl⟩ := good
    have loss : (J.internalEdges W \ J.internalEdges (W.erase v)).card ≤ valence J W v := by
      rw [valence_count]
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro e he
      rcases mem_sdiff.mp he with ⟨h,h'⟩
      have hh := (mem_filter.mp h).2
      simp only [mem_union, mem_filter, h, true_and]
      by_contra! hn
      exact h' (mem_filter.mpr ⟨mem_univ _, mem_erase.mpr ⟨hn.1,hh.1⟩,
        mem_erase.mpr ⟨hn.2,hh.2⟩⟩)
    obtain ⟨V,hV,hmin,hcard⟩ := ih _ (erase_ssubset hv)
    refine ⟨V,hV.trans (erase_subset _ _),hmin,?_⟩
    rw [card_erase_of_mem hv] at hcard
    have hpos := card_pos.mpr (show W.Nonempty from ⟨v,hv⟩)
    have := card_le_card_sdiff_add_card (s := J.internalEdges W)
      (t := J.internalEdges (W.erase v))
    omega

/-- In a subcubic region of minimum degree two, each missing dart
corresponds to a degree-two vertex. -/
theorem valence_ledger (J : FiniteMultiGraph) (V : Finset J.Vertex)
    (hc : ∀ v, J.degree v ≤ 3) (hmin : ∀ v ∈ V, 2 ≤ valence J V v) :
    (∀ v, valence J V v ≤ 3) ∧
    (∑ v ∈ V, valence J V v) = 2 * (J.internalEdges V).card ∧
    (∑ v ∈ V, valence J V v) + (V.filter fun v => valence J V v = 2).card =
      V.card * 3 := by
  have high (v : J.Vertex) : valence J V v ≤ 3 := by
    apply le_trans _ (hc v)
    rw [valence_count]
    have h : J.internalEdges V ⊆ univ.filter (fun _ => (1 : F₂) ≠ 0) :=
      fun e _ => mem_filter.mpr ⟨mem_univ e, one_ne_zero⟩
    exact Nat.add_le_add (card_le_card (filter_subset_filter _ h))
      (card_le_card (filter_subset_filter _ h))
  have hsum : (∑ v ∈ V, valence J V v) = 2 * (J.internalEdges V).card := by
    simp_rw [valence_count]
    rw [sum_add_distrib]
    have count (f : J.Edge → J.Vertex) (h : ∀ e ∈ J.internalEdges V, f e ∈ V) :
        (∑ v ∈ V, ((J.internalEdges V).filter fun e => f e = v).card) =
          (J.internalEdges V).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      exact sum_congr rfl (fun e he => by simp [h e he])
    rw [count J.src (fun e he => (mem_filter.mp he).2.1),
      count J.dst (fun e he => (mem_filter.mp he).2.2), two_mul]
  have ledger : (∑ v ∈ V, valence J V v) + (V.filter fun v => valence J V v = 2).card =
      V.card * 3 := by
    rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    have pt (v : J.Vertex) (hv : v ∈ V) :
        valence J V v + (if valence J V v = 2 then 1 else 0) = 3 := by
      have hlo := hmin v hv
      have hhi := high v
      split <;> omega
    rw [sum_congr rfl pt, sum_const, smul_eq_mul]
  exact ⟨high, hsum, ledger⟩

theorem walkCore (J : FiniteMultiGraph) (k : ℕ) (hk : 1000 ≤ k) (hv : 2*k-2 ≤ J.vertexCount)
    (hc : ∀ v, J.degree v ≤ 3) (P : Finset J.Vertex) (hp : 50 * P.card < k)
    (hd : ∀ v, v ∉ P → J.degree v = 3) :
    ∃ V : Finset J.Vertex, Disjoint V P ∧ 100 * V.card ≥ 191*k ∧
      (∀ v ∈ V, 2 ≤ valence J V v ∧ valence J V v ≤ 3) ∧
      50 * (V.filter fun v => valence J V v = 2).card < 3*k := by
  have hcut : J.cutEdges Pᶜ = J.cutEdges P := by
    ext e
    simp only [FiniteMultiGraph.cutEdges, mem_filter, mem_univ, true_and, mem_compl]
    tauto
  have hb : (J.cutEdges P).card ≤ 3 * P.card := by
    have hs := J.sum_region_degree P
    have hm : (∑ v ∈ P, J.degree v) ≤ ∑ _v ∈ P, 3 := sum_le_sum (fun v _ => hc v)
    simp only [sum_const, smul_eq_mul] at hm
    omega
  have hW := J.sum_region_degree Pᶜ
  have hwdeg (v : J.Vertex) (h : v ∈ Pᶜ) := hd v (mem_compl.mp h)
  rw [hcut, sum_congr rfl hwdeg, sum_const, smul_eq_mul] at hW
  obtain ⟨V,hV,hmin,hcard⟩ := pruneSurplus J Pᶜ
  obtain ⟨high, hsum, ledger⟩ := valence_ledger J V hc hmin
  have htotal : P.card + Pᶜ.card = J.vertexCount := by
    simp [card_add_card_compl, FiniteMultiGraph.Vertex]
  have hvle := card_le_card hV
  exact ⟨V,disjoint_left.mpr (fun _ hx => mem_compl.mp (hV hx)),by omega,
    fun v h => ⟨hmin v h, high v⟩, by omega⟩

end WalkCore

section Turns
open Finset

private def rot (n : ℕ) [NeZero n] (b : Bool) : Equiv.Perm (Fin n) :=
  Equiv.addRight (if b then 1 else -1)

private def flips {A : Type} (c : A → Bool) (x y : A) : ℕ :=
  if c x = c y then 0 else 1

private lemma local_turns {A : Type} [Fintype A] (c : A → Bool)
    (h : Fintype.card A = 2 ∨ Fintype.card A = 3) :
    ∃ r : Bool → Equiv.Perm A, (∀ b x, r b x ≠ x) ∧
      (∀ x, r true x = r false x → Fintype.card A = 2) ∧
      ∀ b, ∑ x, flips c x (r b x) ≤ 2 := by
  have aux (n : ℕ) [NeZero n] (hn : Fintype.card A = n)
      (h1 : ∀ b x, rot n b x ≠ x)
      (h2 : ∀ x, rot n true x = rot n false x → n = 2)
      (h3 : ∀ (b : Bool) (d : Fin n → Bool), ∑ x, flips d x (rot n b x) ≤ 2) :
      ∃ r : Bool → Equiv.Perm A, (∀ b x, r b x ≠ x) ∧
        (∀ x, r true x = r false x → Fintype.card A = 2) ∧
        ∀ b, ∑ x, flips c x (r b x) ≤ 2 := by
    let e := Fintype.equivFinOfCardEq hn
    refine ⟨fun b => e.trans ((rot n b).trans e.symm), ?_, ?_, ?_⟩
    · intro b x he
      apply h1 b (e x)
      simpa using congrArg e he
    · intro x he
      apply hn.trans
      apply h2 (e x)
      simpa using congrArg e he
    · intro b
      rw [← Equiv.sum_comp e.symm]
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using! h3 b (c ∘ e.symm)
  rcases h with h | h
  · exact aux 2 h (by decide) (by decide) (by decide)
  · exact aux 3 h (by decide) (by decide) (by decide)

variable (J : FiniteMultiGraph) (V : Finset J.Vertex)

private lemma departure (d : CoreDart J V) : tail J d.val ∈ V := by
  have h := (Finset.mem_filter.mp d.property).2
  unfold tail
  split
  · exact h.1
  · exact h.2

private lemma sum_departures (g : CoreDart J V → ℕ) :
    ∑ d, g d = ∑ v ∈ V, ∑ d : Leaving J V v, g d.val := by
  rw [← Fintype.sum_fiberwise (fun d : CoreDart J V => tail J d.val) g]
  refine (sum_subset (subset_univ V) ?_).symm
  intro v _ hv
  exact sum_eq_zero fun d _ => (hv (d.property ▸ departure J V d.val)).elim

theorem dart_count : Fintype.card (CoreDart J V) = ∑ v ∈ V, valence J V v := by
  simpa [leaving_card] using sum_departures J V (fun _ => 1)

/-- Reverse the incoming dart, then rotate among the two or three outgoing darts.
Each choice of rotation changes the colour at most twice at each vertex. -/
theorem rawTurns (U : Submodule F₂ J.EdgeWord)
    (hd : ∀ v ∈ V, 2 ≤ valence J V v ∧ valence J V v ≤ 3) :
    ∃ f : Bool → Equiv.Perm (CoreDart J V),
      (∀ d b, headV J d.val = tail J (f b d).val ∧ (f b d).val ≠ flipD J d.val) ∧
      (∑ d, forced J V f d) ≤ 2 * (V.filter fun v => valence J V v = 2).card ∧
      (∑ d, ∑ b : Bool, changeBit J U d.val (f b d).val) ≤ V.card * 4 := by
  let c (d : CoreDart J V) := decide (d.val.1 ∈ active J U)
  have hr (v : J.Vertex) : ∃ r : Bool → Equiv.Perm (Leaving J V v),
      (∀ b x, r b x ≠ x) ∧
      (∀ x, r true x = r false x → valence J V v = 2) ∧
      ∀ b, ∑ x, flips (fun d : Leaving J V v => c d.val) x (r b x) ≤ 2 := by
    by_cases h : v ∈ V
    · rw [← leaving_card J V v]
      apply local_turns
      rw [leaving_card]
      have := hd v h
      omega
    · haveI : IsEmpty (Leaving J V v) :=
        ⟨fun d => h (d.property ▸ departure J V d.val)⟩
      exact ⟨fun _ => Equiv.refl _, fun _ x => isEmptyElim x,
        fun x => isEmptyElim x, fun _ => by simp⟩
  choose r hr1 hr2 hr3 using hr
  let rotD (b : Bool) : Equiv.Perm (CoreDart J V) :=
    Equiv.ofFiberEquiv (f := fun d : CoreDart J V => tail J d.val)
      (g := fun d : CoreDart J V => tail J d.val)
      (fun v => r v b)
  let f (b : Bool) := (flipCore J V).trans (rotD b)
  have inv (d : CoreDart J V) : flipCore J V (flipCore J V d) = d :=
    (flipCore J V).symm_apply_apply d
  have apply_rot (b : Bool) (v : J.Vertex) (d : Leaving J V v) :
      f b (flipCore J V d.val) = (r v b d).val := by
    change rotD b (flipCore J V (flipCore J V d.val)) = _
    rw [inv]
    rcases d with ⟨d, rfl⟩
    rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · intro d b
    let x : Leaving J V (tail J (flipD J d.val)) := ⟨flipCore J V d, rfl⟩
    have hx : f b d = (r _ b x).val := by
      simpa only [x, inv] using apply_rot b _ x
    rw [hx]
    constructor
    · rw [(r _ b x).property]
      cases he : d.val.2 <;> simp [tail, headV, flipD, he]
    · exact fun he => hr1 _ b x (Subtype.ext (Subtype.ext he))
  · rw [← Equiv.sum_comp (flipCore J V), sum_departures J V, card_filter, mul_sum]
    apply sum_le_sum
    intro v _
    by_cases h : valence J V v = 2
    · calc
        _ ≤ ∑ _ : Leaving J V v, (1 : ℕ) := by
          apply sum_le_sum
          intro d _
          unfold forced
          split <;> decide
        _ = _ := by simp [leaving_card, h]
    · rw [if_neg h, mul_zero]
      refine le_of_eq (sum_eq_zero ?_)
      intro d _
      unfold forced
      rw [apply_rot, apply_rot, if_neg]
      exact fun he => h (hr2 v d (Subtype.ext he))
  · rw [← Equiv.sum_comp (flipCore J V), sum_departures J V]
    calc
      _ ≤ ∑ _v ∈ V, (4 : ℕ) := by
        apply sum_le_sum
        intro v _
        rw [sum_comm]
        calc
          _ ≤ ∑ _ : Bool, (2 : ℕ) := by
            apply sum_le_sum
            intro b _
            simp_rw [apply_rot]
            exact hr3 v b
          _ = 4 := by simp
      _ = _ := by simp

theorem turns (U : Submodule F₂ J.EdgeWord) (k : ℕ)
    (hv : 100 * V.card ≥ 191*k)
    (hd : ∀ v ∈ V, 2 ≤ valence J V v ∧ valence J V v ≤ 3)
    (h2 : 50 * (V.filter fun v => valence J V v = 2).card < 3*k) :
    ∃ f : Bool → Equiv.Perm (CoreDart J V), Turns J V U f := by
  obtain ⟨f, hf, hforced, hswitch⟩ := rawTurns J V U hd
  have hcard : Fintype.card (CoreDart J V) +
      (V.filter fun v => valence J V v = 2).card = 3 * V.card := by
    rw [dart_count, card_filter, ← sum_add_distrib]
    have hsum : ∀ v ∈ V, valence J V v + (if valence J V v = 2 then 1 else 0) = 3 := by
      intro v hv'
      have := hd v hv'
      split <;> omega
    rw [sum_congr rfl hsum, sum_const, smul_eq_mul, mul_comm]
  exact ⟨f, hf, by omega, by omega⟩

end Turns

open Finset
namespace Trials

variable {D : Type} [Fintype D] [DecidableEq D] (f : Bool → Equiv.Perm D) {L : ℕ}

abbrev Sample (D : Type) (L : ℕ) := (Fin L → Bool) × D

def bit (w : Fin L → Bool) (i : ℕ) := if h : i < L then w ⟨i,h⟩ else false

def steps (w : Fin L → Bool) : ℕ → Equiv.Perm D
  | 0 => Equiv.refl D
  | t+1 => (steps w t).trans (f (bit w t))

def atStep (s : Sample D L) (t : ℕ) := steps f s.1 t s.2

omit [Fintype D] [DecidableEq D] in
theorem next (s : Sample D L) (t : ℕ) :
    atStep f s (t+1) = f (bit s.1 t) (atStep f s t) := rfl

def fixed (d : D) := if f true d = f false d then 1 else 0

variable (c : D → D → ℕ)

/-- One charge controls both counts. A total at most 1455m bounds
changes by 97m and forced turns by 15m. -/
def score (d : D) (b : Bool) := 15 * c d (f b d) + 97 * fixed f d

def charge (s : Sample D L) :=
  ∑ t ∈ range L, score f c (atStep f s t) (bit s.1 t)

private def invert (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv w := by funext; simp
  right_inv w := by funext; simp

/-- A fixed string of turns permutes the starting darts. Complementary strings
then account equally for the two choices on the next turn. -/
private theorem stationary (t : ℕ) (ht : t < L) :
    2 * (∑ s : Sample D L, score f c (atStep f s t) (bit s.1 t)) =
      Fintype.card (Fin L → Bool) * ∑ d, ∑ b, score f c d b := by
  let a (w : Fin L → Bool) := ∑ d, score f c d (bit w t)
  have hsum : (∑ s : Sample D L, score f c (atStep f s t) (bit s.1 t)) =
      ∑ w, a w := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun w _ => Equiv.sum_comp (steps f w t) (fun d => score f c d (bit w t))
  rw [hsum, two_mul]
  calc
    _ = ∑ w, (a w + a (invert L w)) := by
      rw [sum_add_distrib, Equiv.sum_comp (invert L)]
    _ = ∑ _w : Fin L → Bool, ∑ d, ∑ b, score f c d b := by
      refine sum_congr rfl fun w _ => ?_
      unfold a
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_bool]
      simp only [bit, dif_pos ht, invert, Equiv.coe_fn_mk]
      cases w ⟨t,ht⟩ <;> simp [add_comm]
    _ = _ := by simp

theorem many {m : ℕ} (hm : 0 < m)
    (hfixed : 1000 * (∑ d, fixed f d) ≤ 22 * Fintype.card D)
    (hcost : 1000 * (∑ d, ∑ b, c d (f b d)) ≤ 1350 * Fintype.card D) :
    Fintype.card (Sample D (116*m)) ≤
      100 * (univ.filter fun s : Sample D (116*m) => charge f c s ≤ 1455*m).card := by
  have hsc : 1000 * (∑ d, ∑ b, score f c d b) ≤ 24518 * Fintype.card D := by
    simp only [score, sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ,
      Fintype.card_bool, smul_eq_mul]
    omega
  let N := 116*m
  have htot : 2000 * (∑ s : Sample D N, charge f c s) ≤
      2844088 * (m * Fintype.card (Sample D N)) := by
    unfold charge
    rw [Finset.sum_comm, Finset.mul_sum]
    have h := sum_le_sum (s := range N) (fun t ht => show
        2000 * (∑ s : Sample D N, score f c (atStep f s t) (bit s.1 t)) ≤
        Fintype.card (Fin N → Bool) * (24518 * Fintype.card D) by
      rw [show 2000 = 1000 * 2 by rfl, mul_assoc, stationary f c t (mem_range.mp ht),
        mul_left_comm]
      exact Nat.mul_le_mul_left _ hsc)
    refine h.trans (le_of_eq ?_)
    rw [sum_const, card_range, smul_eq_mul, Fintype.card_prod]
    unfold N
    ring
  let good (s : Sample D N) := charge f c s ≤ 1455*m
  letI : DecidablePred good := fun s => inferInstanceAs (Decidable (charge f c s ≤ _))
  have hbad : (univ.filter (fun s => ¬ good s)).card * (1455*m) ≤
      ∑ s : Sample D N, charge f c s := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine (sum_le_sum fun s hs => le_of_not_ge (mem_filter.mp hs).2).trans ?_
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hcards := card_filter_add_card_filter_not (s := univ) good
  rw [card_univ] at hcards
  change Fintype.card (Sample D N) ≤ 100 * (univ.filter good).card
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [← hcards, mul_add] at htot
  rw [← hcards, mul_add, mul_left_comm m 100]
  rw [mul_left_comm, mul_comm _ m] at hbad
  omega

omit [Fintype D] in
theorem cheap_bound {m : ℕ} {s : Sample D (116*m)} (hs : charge f c s ≤ 1455*m) :
    (∑ t ∈ range (116*m), c (atStep f s t) (atStep f s (t+1))) ≤ 97*m ∧
    (∑ t ∈ range (116*m), fixed f (atStep f s t)) ≤ 15*m := by
  simp only [charge, score, sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [next]
  omega

omit [Fintype D] in
/-- Once the dart sequence is known, only the choices at forced turns can vary. -/
theorem preimages {u : ℕ} (S : Finset (Sample D L))
    (h : ∀ s ∈ S, (∑ t ∈ range L, fixed f (atStep f s t)) ≤ u)
    (heq : ∀ s ∈ S, ∀ r ∈ S, ∀ t ≤ L, atStep f s t = atStep f r t) :
    S.card ≤ 2 ^ u := by
  by_cases hS : S.Nonempty
  · obtain ⟨r, hr⟩ := hS
    let T := univ.filter fun i : Fin L =>
      f true (atStep f r i.val) = f false (atStep f r i.val)
    have ht : T.card ≤ u := by
      have hfix := h r hr
      rw [← Fin.sum_univ_eq_sum_range] at hfix
      simpa [T, fixed, Finset.sum_boole] using hfix
    let key (s : ↥S) (i : ↥T) := s.val.1 i.val
    have hi : Function.Injective key := by
      intro x y hxy
      apply Subtype.ext
      apply Prod.ext
      · funext i
        by_cases hit : i ∈ T
        · exact congrFun hxy ⟨i,hit⟩
        have hne : f true (atStep f r i.val) ≠ f false (atStep f r i.val) :=
          fun h' => hit (mem_filter.mpr ⟨mem_univ _,h'⟩)
        have hx := heq _ x.property r hr i.val i.isLt.le
        have hy := heq _ y.property r hr i.val i.isLt.le
        have hu := heq _ x.property _ y.property (i.val+1) i.isLt
        rw [next, next, hx, hy] at hu
        simp only [bit, dif_pos i.isLt, Fin.eta] at hu
        cases h1 : x.val.1 i <;> cases h2 : y.val.1 i <;> simp [h1, h2, hne, Ne.symm hne] at hu ⊢
      · exact heq _ x.property _ y.property 0 (Nat.zero_le _)
    have hp := Fintype.card_le_of_injective key hi
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hp
    exact hp.trans (Nat.pow_le_pow_right (by decide) ht)
  · simp [not_nonempty_iff_eq_empty.mp hS]

private theorem large {k m n : ℕ} (hm : 10000 ≤ m) (hk : 1 ≤ k)
    (hhi : k < 2 ^ (100*(m+1))) (hn : n ≤ 2*k+2) :
    100 * (2 ^ (15*m) * (n * n)) < 2 ^ (116*m) * k := by
  have hn' : n ≤ 4*k := by omega
  have hn2 : n*n ≤ (4*k)*(4*k) := Nat.mul_le_mul hn' hn'
  have hh : 1600*k < 2 ^ (101*m) := calc
    1600*k < 2 ^ 11 * 2 ^ (100*(m+1)) := Nat.mul_lt_mul_of_lt_of_lt (by norm_num) hhi
    _ = 2 ^ (11 + 100*(m+1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 100 * (2 ^ (15*m) * ((4*k)*(4*k))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn2)
    _ = 2 ^ (15*m) * (1600*k) * k := by ring
    _ < 2 ^ (15*m) * 2 ^ (101*m) * k :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hh (by positivity)) hk
    _ = _ := by rw [← pow_add, show 15*m + 101*m = 116*m by omega]

/-- Find two distinct low-cost routes with the same ordered endpoints. -/
theorem collide {k m : ℕ} (hm : 10000 ≤ m) (hk : 1 ≤ k)
    (hhi : k < 2 ^ (100*(m+1))) (hD : k ≤ Fintype.card D)
    (hfixed : 1000 * (∑ d, fixed f d) ≤ 22 * Fintype.card D)
    (hcost : 1000 * (∑ d, ∑ b, c d (f b d)) ≤ 1350 * Fintype.card D)
    {V : Type} [Fintype V] (hn : Fintype.card V ≤ 2*k+2)
    (key : Sample D (116*m) → V × V) :
    ∃ x y : Sample D (116*m), charge f c x ≤ 1455*m ∧ charge f c y ≤ 1455*m ∧
      key x = key y ∧ ∃ t ≤ 116*m, atStep f x t ≠ atStep f y t := by
  classical
  by_contra! hnopair
  let S := univ.filter fun s : Sample D (116*m) => charge f c s ≤ 1455*m
  have hbound : S.card ≤ 2 ^ (15*m) * Fintype.card (V × V) := by
    rw [← card_univ]
    refine card_le_mul_card_image_of_maps_to (f := key) (fun _ _ => mem_univ _) _ ?_
    intro a _
    refine preimages f _ ?_ ?_
    · exact fun _ h => (cheap_bound f c (mem_filter.mp (mem_filter.mp h).1).2).2
    rintro x hx y hy
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    exact hnopair x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 (hx'.trans hy'.symm)
  have h := (many f c (by omega : 0 < m) hfixed hcost).trans (Nat.mul_le_mul_left 100 hbound)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod] at h
  exact not_le_of_gt (large hm hk hhi hn) ((Nat.mul_le_mul_left _ hD).trans h)

end Trials

end Erdos1016.Direct
