module

public import Erdos1016.Pancyclic.Supporting.Walks
public import Erdos1016.Pancyclic.Supporting.Graph.Multigraph.ForestCharacterization

@[expose] public section

/-! # Extracting a circuit with few possible restrictions -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

section WalkExtract
open Nonbacktracking.ShortWalks

variable {J : FiniteMultiGraph} {x : J.EdgeWord}

private theorem dart_unique (hf : J.IsForestWord x) {d e : Dart J}
    (hd : x d.1 ≠ 0) (he : x e.1 ≠ 0)
    (ht : tail J d = tail J e) (hh : headV J d = headV J e) : d = e := by
  rcases d with ⟨a, u⟩
  rcases e with ⟨b, v⟩
  have hab : a = b := by
    apply hf.2.1 _ _ hd he
    cases u <;> cases v <;> simp [tail, headV] at ht hh <;> tauto
  subst b
  have hne := hf.1 a hd
  cases u <;> cases v <;> simp [tail, hne, Ne.symm hne] at ht ⊢

private theorem dart_walk (hf : J.IsForestWord x) (L : ℕ) (p : ℕ → Dart J)
    (hp : Route J L p) (hx : ∀ t ≤ L, x (p t).1 ≠ 0) :
    ∃ a : (J.selectedGraph x).Walk (tail J (p 0)) (headV J (p L)),
      Reduced a ∧ ∀ t ≤ L, a.getVert t = tail J (p t) ∧ a.getVert (t+1) = headV J (p t) := by
  have adj (d : Dart J) (h : x d.1 ≠ 0) :
      (J.selectedGraph x).Adj (tail J d) (headV J d) := by
    have hne := hf.1 _ h
    refine ⟨?_, _, h, ?_⟩ <;> cases h0 : d.2 <;> simp [tail, headV, h0, hne, Ne.symm hne]
  induction L generalizing p with
  | zero =>
      have ha := adj (p 0) (hx 0 le_rfl)
      exact ⟨.cons ha .nil, ⟨trivial, by simp⟩, fun t ht => by
        have : t = 0 := by omega
        subst t
        exact ⟨rfl, rfl⟩⟩
  | succ L ih =>
      have ha := adj (p 0) (hx 0 (Nat.zero_le _))
      obtain ⟨a, hr, ht⟩ := ih (fun i => p (i+1)) (fun t h => hp (t+1) (by omega))
        (fun t h => hx (t+1) (by omega))
      have h0 := hp 0 (by omega)
      let b := a.copy h0.1.symm rfl
      have hb (n) : b.getVert n = a.getVert n := by simp [b]
      refine ⟨.cons ha b, ⟨by simpa [b] using hr, ?_⟩, ?_⟩
      · intro _ h
        apply h0.2
        rw [hb, (ht 0 (Nat.zero_le _)).2] at h
        have ht' : tail J (flipD J (p 0)) = headV J (p 0) := by
          cases h' : (p 0).2 <;> simp [flipD, tail, headV, h']
        have hh' : headV J (flipD J (p 0)) = tail J (p 0) := by
          cases h' : (p 0).2 <;> simp [flipD, tail, headV, h']
        exact dart_unique hf (d := p 1) (e := flipD J (p 0))
          (hx 1 (by omega)) (hx 0 (by omega))
          (h0.1.symm.trans ht'.symm) (h.trans hh'.symm)
      · rintro (_ | t) h
        · exact ⟨rfl, b.getVert_zero⟩
        change b.getVert t = _ ∧ b.getVert (t + 1) = _
        rw [hb, hb]
        exact ht t (by omega)

/-- Distinct nonbacktracking routes with the same endpoints cannot lie in a forest. -/
theorem walkExtract (J : FiniteMultiGraph) (L : ℕ) (p q : ℕ → Dart J)
    (hp : Route J L p) (hq : Route J L q) (hs : tail J (p 0) = tail J (q 0))
    (he : headV J (p L) = headV J (q L)) (hneq : ∃ t ≤ L, p t ≠ q t) :
    ∃ C, circuit J C ∧ C ⊆ (Finset.range (L+1)).image (fun t => (p t).1) ∪
        (Finset.range (L+1)).image (fun t => (q t).1) := by
  let E := (Finset.range (L+1)).image (fun t => (p t).1) ∪
           (Finset.range (L+1)).image (fun t => (q t).1)
  let y : J.EdgeWord := fun e => if e ∈ E then 1 else 0
  by_cases hf : J.IsForestWord y
  · have hxp (t) (ht : t ≤ L) : y (p t).1 ≠ 0 := by
      have h : (p t).1 ∈ E := Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun i => (p i).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
      simp [y,h]
    have hxq (t) (ht : t ≤ L) : y (q t).1 ≠ 0 := by
      have h : (q t).1 ∈ E := Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun i => (q i).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
      simp [y,h]
    obtain ⟨a, ha, hta⟩ := dart_walk hf L p hp hxp
    obtain ⟨b, hb, htb⟩ := dart_walk hf L q hq hxq
    have h : a.copy hs he = b := congrArg Subtype.val (hf.2.2.path_unique
      ⟨a.copy hs he, reduced_isPath_of_acyclic hf.2.2 _ ((reduced_copy a hs he).mpr ha)⟩
      ⟨_, reduced_isPath_of_acyclic hf.2.2 b hb⟩)
    have eq (n) : a.getVert n = b.getVert n := by rw [← h]; simp
    obtain ⟨t, ht, hn⟩ := hneq
    exact (hn (dart_unique hf (hxp t ht) (hxq t ht)
      (((hta t ht).1.symm.trans (eq t)).trans (htb t ht).1)
      (((hta t ht).2.symm.trans (eq _)).trans (htb t ht).2))).elim
  obtain ⟨z, hn, hz⟩ := J.exists_even_support_of_not_forest y hf
  obtain ⟨C, hC, hsub⟩ := shortCircuit J z.val z.property hn
  refine ⟨C, hC, fun e h => ?_⟩
  change e ∈ E
  by_contra hne
  exact hz e (Finset.mem_filter.mp (hsub h)).2 (if_neg hne)

end WalkExtract

section WalkLabels
open Finset

variable (J : FiniteMultiGraph) (U : Submodule F₂ J.EdgeWord)

private def bit (e : J.Edge) : U → F₂ := fun z => z.val e

private lemma zero_bit {e : J.Edge} (h : e ∉ active J U) : bit J U e = 0 := by
  classical
  funext z
  by_contra he
  exact h (mem_filter.mpr ⟨mem_univ _, z.val, z.property, he⟩)

private lemma old_turn (hU : U ≤ J.CycleSpace) {d e : Dart J}
    (he : headV J d = tail J e) (hne : e ≠ flipD J d)
    (hd : ends J U (headV J d) ≤ 2)
    (ha : d.1 ∈ active J U) (hb : e.1 ∈ active J U) :
    bit J U d.1 = bit J U e.1 := by
  classical
  let v := headV J d
  let S := univ.filter fun a : Dart J => a.1 ∈ active J U ∧ tail J a = v
  have hcard : S.card = ends J U v := by
    dsimp [S]
    erw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
    simp only [ends, FiniteMultiGraph.selectedDegree, card_eq_sum_ones, sum_filter,
      Fintype.sum_bool, tail, sum_add_distrib]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;>
      by_cases h : i ∈ active J U <;> simp [h]
  have hs : S = {e, flipD J d} := by
    symm
    apply eq_of_subset_of_card_le
    · have hrev : tail J (flipD J d) = v := by
        rcases d with ⟨a, b⟩
        cases b <;> rfl
      exact insert_subset (mem_filter.mpr ⟨mem_univ _, hb, he.symm⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, ha, hrev⟩))
    · rw [hcard, card_pair hne]
      exact hd
  funext z
  have hsum : ∑ a ∈ S, z.val a.1 = J.boundary z.val v := by
    dsimp [S]
    rw [sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [Fintype.sum_bool]
    by_cases h : a ∈ active J U
    · simp [tail, h]
    · have hz : z.val a = 0 := congrFun (zero_bit J U h) z
      simp [hz]
  have hz : J.boundary z.val = 0 := hU z.property
  rw [hs, sum_pair hne, hz] at hsum
  change z.val e.1 + z.val d.1 = 0 at hsum
  change z.val d.1 = z.val e.1
  have hself (a : F₂) : a + a = 0 := by fin_cases a <;> decide
  exact add_left_cancel (hsum.trans (hself _).symm)

/-- Record one edge evaluation per old run, including the zero evaluation. -/
private def labels (p : ℕ → Dart J) (t : ℕ) : Finset (U → F₂) := by
  classical
  exact insert 0 ((range (t+1)).image fun s => bit J U (p s).1)

private lemma label_count (P : Finset J.Vertex) (hU : U ≤ J.CycleSpace)
    (hd : ∀ v, v ∉ P → ends J U v ≤ 2)
    (m : ℕ) (p : ℕ → Dart J) (hp : Cheap J P U m p) :
    2 * (labels J U p (116*m)).card ≤ 97*m + 4 := by
  classical
  have aux (t : ℕ) (ht : t ≤ 116*m) :
      2 * (labels J U p t).card ≤
        (∑ s ∈ range t, changeBit J U (p s) (p (s+1))) +
          3 + if (p t).1 ∈ active J U then 1 else 0 := by
    induction t with
    | zero =>
      by_cases ha : (p 0).1 ∈ active J U
      · have hc : (labels J U p 0).card ≤ 1 + 1 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right
            (card_image_le.trans (card_range _).le) _)
        simp [ha]
        omega
      · simp [labels, zero_bit J U ha, ha]
    | succ t ih =>
      specialize ih (by omega)
      have hstep : labels J U p (t+1) =
          insert (bit J U (p (t+1)).1) (labels J U p t) := by
        unfold labels
        rw [range_add_one (n := t+1), image_insert, insert_comm]
      rw [sum_range_succ, hstep]
      by_cases hb : (p (t+1)).1 ∈ active J U
      · by_cases ha : (p t).1 ∈ active J U
        · have heq := old_turn J U hU (hp.1 t ht).1 (hp.1 t ht).2
            (hd _ (hp.2.1 t (by omega)).2) ha hb
          have mem : bit J U (p (t+1)).1 ∈ labels J U p t := by
            rw [← heq]
            exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self t)))
          rw [insert_eq_of_mem mem]
          simpa [changeBit, ha, hb] using ih
        · have hc := card_insert_le (bit J U (p (t+1)).1) (labels J U p t)
          simp [changeBit, ha, hb] at ih ⊢
          omega
      · rw [zero_bit J U hb, insert_eq_of_mem (show 0 ∈ labels J U p t from mem_insert_self _ _)]
        by_cases ha : (p t).1 ∈ active J U <;>
          simp [changeBit, ha, hb] at ih ⊢ <;> omega
  have hc := aux (116*m) le_rfl
  have hs := hp.2.2
  split at hc <;> omega

theorem walkLabels (P : Finset J.Vertex) (U : Submodule F₂ J.EdgeWord)
    (hU : U ≤ J.CycleSpace) (hd : ∀ v, v ∉ P → ends J U v ≤ 2)
    (m : ℕ) (hm : 10000 ≤ m) (p q : ℕ → Dart J) (hp : Cheap J P U m p)
    (hq : Cheap J P U m q) (C : Finset J.Edge)
    (h : C ⊆ (range (116*m+1)).image (fun t => (p t).1) ∪
      (range (116*m+1)).image (fun t => (q t).1)) :
    options J U C ≤ 2 ^ (98*m) := by
  classical
  let L := labels J U p (116*m) ∪ labels J U q (116*m)
  have hL : L.card ≤ 98*m := by
    have h₁ := label_count J U P hU hd m p hp
    have h₂ := label_count J U P hU hd m q hq
    have := card_union_le (labels J U p (116*m)) (labels J U q (116*m))
    unfold L
    omega
  have hmem (e : ↥C) : bit J U e.val ∈ L := by
    rcases mem_union.mp (h e.property) with hp' | hq'
    · obtain ⟨t, ht, heq⟩ := mem_image.mp hp'
      exact mem_union_left _ (mem_insert_of_mem
        (mem_image.mpr ⟨t, ht, congrArg (bit J U) heq⟩))
    · obtain ⟨t, ht, heq⟩ := mem_image.mp hq'
      exact mem_union_right _ (mem_insert_of_mem
        (mem_image.mpr ⟨t, ht, congrArg (bit J U) heq⟩))
  let f : (↥L → F₂) → ↥C → F₂ := fun y e => y ⟨_, hmem e⟩
  have hs : Set.range (fun z : U => fun e : ↥C => z.val e.val) ⊆ Set.range f := by
    rintro _ ⟨z, rfl⟩
    exact ⟨fun l => l.val z, rfl⟩
  refine (Nat.card_mono (Set.finite_range f) hs).trans
    ((Nat.card_le_card_of_surjective (Set.rangeFactorization f)
      Set.rangeFactorization_surjective).trans ?_)
  rw [Nat.card_fun]
  simpa [F₂, Nat.card_zmod] using Nat.pow_le_pow_right (by decide : 0 < 2) hL

end WalkLabels

section Walk
open Finset Trials

/-- Prune to minimum degree two. Leave the degree-two vertices in the graph
and charge their forced turns in the count of distinct walks. -/
theorem low_cycle (J : FiniteMultiGraph) (U : Submodule F₂ J.EdgeWord) (hU : U ≤ J.CycleSpace)
    (k m : ℕ) (hm : 10000 ≤ m) (hlo : 2 ^ (100*m) ≤ k) (hhi : k < 2 ^ (100*(m+1)))
    (hv : 2*k-2 ≤ J.vertexCount) (hv' : J.vertexCount ≤ 2*k+2) (hc : ∀ v, J.degree v ≤ 3)
    (P : Finset J.Vertex) (hp : 50 * P.card < k)
    (hd : ∀ v, v ∉ P → J.degree v = 3 ∧ ends J U v ≤ 2) :
    ∃ C, circuit J C ∧ C.card ≤ 240*m ∧ Disjoint (verts J C) P ∧ options J U C ≤ 2 ^ (98*m) := by
  have hk : 1000 ≤ k :=
    calc
      1000 ≤ 2^10 := by decide
      _ ≤ 2 ^ (100*m) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ k := hlo
  obtain ⟨V, hVP, hV, hdeg, htwo⟩ := walkCore J k hk hv hc P hp (fun v h => (hd v h).1)
  obtain ⟨f, hr, hf, hs⟩ := turns J V U k hV hdeg htwo
  have hD : k ≤ Fintype.card (CoreDart J V) := by
    rw [dart_count]
    have hh : (∑ _v ∈ V, 2) ≤ ∑ v ∈ V, valence J V v :=
      sum_le_sum fun v h => (hdeg v h).1
    simp only [sum_const, smul_eq_mul] at hh
    omega
  let c (d e : CoreDart J V) := changeBit J U d.val e.val
  let p (s : Sample (CoreDart J V) (116*m)) (t : ℕ) := (atStep f s t).val
  let key (s : Sample (CoreDart J V) (116*m)) :=
    (tail J (p s 0), headV J (p s (116*m)))
  have hn : Fintype.card J.Vertex ≤ 2*k+2 := by simpa [FiniteMultiGraph.Vertex] using hv'
  obtain ⟨x,y,hx,hy,hkey,t,ht,hne⟩ := collide f c hm (by omega : 1 ≤ k) hhi hD hf hs hn key
  have cheap (s : Sample (CoreDart J V) (116*m)) (h : charge f c s ≤ 1455*m) :
      Cheap J P U m (p s) := by
    refine ⟨fun u _ => hr (atStep f s u) (Trials.bit s.1 u), ?_, (cheap_bound f c h).1⟩
    intro u _
    have hd' := (mem_filter.mp (atStep f s u).property).2
    have h1 := disjoint_left.mp hVP hd'.1
    have h2 := disjoint_left.mp hVP hd'.2
    unfold p tail headV
    split <;> exact ⟨by assumption, by assumption⟩
  obtain ⟨C,hC,hsub⟩ := walkExtract J (116*m) (p x) (p y) (cheap x hx).1 (cheap y hy).1
    (congrArg Prod.fst hkey) (congrArg Prod.snd hkey) ⟨t,ht,fun e => hne (Subtype.ext e)⟩
  refine ⟨C,hC,?_,?_,walkLabels J P U hU (fun v h => (hd v h).2) m hm (p x) (p y)
    (cheap x hx) (cheap y hy) C hsub⟩
  · have h := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
    rw [card_range] at h
    omega
  · have he (e : J.Edge) (he : e ∈ C) : J.src e ∈ V ∧ J.dst e ∈ V := by
      rcases mem_union.mp (hsub he) with h | h
      · obtain ⟨u,_,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp (atStep f x u).property).2
      · obtain ⟨u,_,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp (atStep f y u).property).2
    refine Disjoint.mono_left ?_ hVP
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨e,a,rfl⟩ := mem_image.mp h
      exact (he e a).1
    · obtain ⟨e,a,rfl⟩ := mem_image.mp h
      exact (he e a).2

end Walk

end Erdos1016.Direct
