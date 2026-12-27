module

public import Erdos1016.Pancyclic.Supporting.Extremal.Construction.RecursiveShortcutGraph

@[expose] public section

/-! # Binary shortcuts and prefix chords -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

open SimpleGraph Erdos1016.Extremal Erdos1016.Problem1016

section Paths

private theorem cycle_wrap_adj {n : ℕ} (hn : 2 ≤ n) {v w : Fin n}
    (hv : v.val + 1 = n) (hw : w.val = 0) : (cycleGraph n).Adj v w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show v = Fin.last (m+1) from Fin.ext (by simp; omega),
      show w = 0 from Fin.ext hw]
  exact (show (cycleGraph (m+2)).Adj 0 (Fin.last (m+1)) by simp [cycleGraph_adj]).symm

/-- Extend a path through the next d unused vertices of the ambient cycle. -/
private theorem extendPath {n : ℕ} {G : SimpleGraph (Fin n)} (hc : cycleGraph n ≤ G)
    {u v : Fin n} (p : G.Walk v u) (hp : p.IsPath) (hb : ∀ x ∈ p.support, x.val ≤ v.val)
    (d : ℕ) (hd : v.val + d < n) :
    ∃ q : G.Walk ⟨v.val + d, hd⟩ u, q.IsPath ∧ q.length = p.length + d ∧
      ∀ x ∈ q.support, x.val ≤ v.val + d := by
  induction d with
  | zero => exact ⟨p, hp, rfl, hb⟩
  | succ d ih =>
    obtain ⟨q, hq, hlen, hbound⟩ := ih (by omega)
    have step : G.Adj ⟨v.val + (d+1), hd⟩ ⟨v.val + d, by omega⟩ :=
      hc (pathGraph_le_cycleGraph (pathGraph_adj.mpr (.inr rfl)))
    refine ⟨Walk.cons step q, (Walk.cons_isPath_iff _ _).mpr ⟨hq, fun h => ?_⟩,
      by rw [Walk.length_cons, hlen]; rfl, ?_⟩
    · exact Nat.not_succ_le_self _ (hbound _ h)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (hbound x hx).trans (Nat.le_succ _)

/-- A path of at least two edges cannot use the edge between its endpoints. -/
theorem closePath {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) (hclose : G.Adj v u) :
    HasCycleLength G (p.length + 1) := by
  refine ⟨v, Walk.cons hclose p, cycle_of_path_and_closing_edge G p hp hclose ?_, rfl⟩
  cases p with
  | nil => simp at hlen
  | @cons _ x _ h q =>
    obtain ⟨hq, havoid⟩ := (Walk.cons_isPath_iff h q).mp hp
    rw [Walk.edges_cons, List.mem_cons]
    rintro (heq | hmem)
    · have hxb : x = v := by
        rcases Sym2.eq_iff.mp heq with ⟨_, hax⟩ | ⟨hbx, _⟩
        · exact (h.ne hax).elim
        · exact hbx.symm
      subst x
      rw [Walk.length_cons, (Walk.isPath_iff_nil.mp hq).eq_nil, Walk.length_nil] at hlen
      omega
    · exact havoid (Walk.snd_mem_support_of_mem_edges q hmem)

/-- Starting with a cycle, adding a set of chords costs at most its size. -/
private lemma chord_bound {n : ℕ} (hn : 3 ≤ n) (S : Finset (Sym2 (Fin n))) :
    excess n (cycleGraph n ⊔ fromEdgeSet (S : Set (Sym2 (Fin n)))) ≤ S.card := by
  let G := cycleGraph n ⊔ fromEdgeSet (S : Set (Sym2 (Fin n)))
  have hsub : G.edgeSet ⊆ (cycleGraph n).edgeSet ∪ (S : Set (Sym2 (Fin n))) := by
    change (cycleGraph n ⊔ fromEdgeSet (S : Set (Sym2 (Fin n)))).edgeSet ⊆ _
    rw [edgeSet_sup, edgeSet_fromEdgeSet]
    exact Set.union_subset_union_right _ Set.diff_subset
  have hcard : G.edgeSet.ncard ≤ n + S.card := by
    refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [cycleGraph_edgeSet_ncard n hn]
    simp
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  have hEq : Fintype.card G.edgeSet = G.edgeSet.ncard := by
    rw [← edgeFinset_card, edgeFinset]
    exact (Set.ncard_eq_toFinset_card' _).symm
  change Fintype.card G.edgeSet - n ≤ S.card
  rw [hEq]
  omega

end Paths

section SmallUpper

/-- For orders three through six, close each initial path to make a fan. -/
private theorem fan_bound (n : ℕ) (hn : 3 ≤ n) : h n + 3 ≤ n := by
  let a : Fin n := ⟨0, by omega⟩
  let S := Finset.univ.image fun j : Fin (n - 3) => s(a, (⟨j.val + 2, by omega⟩ : Fin n))
  let G := cycleGraph n ⊔ fromEdgeSet (S : Set (Sym2 (Fin n)))
  have hc : cycleGraph n ≤ G := le_sup_left
  have hp : IsPancyclic G := by
    intro ℓ hmin hmax
    rw [Fintype.card_fin] at hmax
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ℓ ≠ 0 by omega)
    have hadj : G.Adj a ⟨d, by omega⟩ := by
      by_cases h : d+1 = n
      · exact hc (cycle_wrap_adj (by omega) h rfl).symm
      apply Or.inr
      refine (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr ?_, ?_⟩
      · refine Finset.mem_image.mpr ⟨⟨d - 2, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [Nat.sub_add_cancel (show 2 ≤ d by omega)]
      · simp [a, Fin.ext_iff]; omega
    obtain ⟨q, hq, hlen, _⟩ := extendPath hc (Walk.nil : G.Walk a a) Walk.IsPath.nil
      (by simp) d (by simp [a]; omega)
    have he : q.length = d := by simpa using hlen
    simpa only [he] using closePath q hq (by omega) (by simpa [a] using hadj)
  have h := (h_le_excess_of_isPancyclic n _ hp).trans (chord_bound hn S)
  have hS : S.card ≤ n - 3 := Finset.card_image_le.trans_eq (by simp)
  omega

/-- A fan meets the required budget through order six. -/
theorem upper_small (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 6) :
    Problem1016.h n + 3 ≤ Nat.clog 2 n + Extremal.logStar n := by
  apply (fan_bound n hn).trans
  have hs := le_expTower_logStar n
  by_cases h4 : n ≤ 4
  · have ht : expTower 1 < expTower (logStar n) := lt_of_lt_of_le (by
      change 2 < n
      omega) hs
    have hstar := expTower_strictMono.lt_iff_lt.mp ht
    have hlog := two_le_clog_two (show 2 < n by omega)
    omega
  · have ht : expTower 2 < expTower (logStar n) := lt_of_lt_of_le (by
      change 4 < n
      omega) hs
    have hstar := expTower_strictMono.lt_iff_lt.mp ht
    have hlog := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (show 2 ^ 2 < n by omega)
    omega

end SmallUpper

section Chain

/-- A chain of `k` full pieces gives each path length from `k` through `k + 2^k - 1`. -/
theorem chainPath (n k d : ℕ) (G : SimpleGraph (Fin n)) (hn : shortcutSize k + 1 ≤ n)
    (hk : 2 ≤ k) (chain : binaryShortcutGraph k →g G) (hchain : ∀ x, (chain x).val = x.val)
    (hlo : k ≤ d) (hhi : d < k + 2 ^ k) :
    ∃ p : G.Walk ⟨0, by omega⟩ ⟨shortcutSize k, by omega⟩,
      p.IsPath ∧ p.length = d ∧ ∀ x ∈ p.support, x.val ≤ shortcutSize k := by
  obtain ⟨p, hp, hlen, _⟩ := selectedChainPath_family k d hk hlo hhi
  have hinj : Function.Injective chain := by
    intro x y h
    exact Fin.ext ((hchain x).symm.trans ((congrArg Fin.val h).trans (hchain y)))
  have hz : chain (shortcutVertex k 0 (by omega)) = (⟨0, by omega⟩ : Fin n) :=
    Fin.ext ((hchain _).trans shortcutBoundary_zero)
  have hb : chain (shortcutVertex k k (by omega)) = (⟨shortcutSize k, by omega⟩ : Fin n) :=
    Fin.ext (hchain _)
  refine ⟨(p.map chain).copy hz hb, (Walk.isPath_copy _ hz hb).2
    (Walk.map_isPath_of_injective hinj hp), by simp [hlen], ?_⟩
  intro x hx
  simp only [Walk.support_copy, Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  rw [hchain]
  exact Nat.le_of_lt_succ y.isLt

/-- Closing a chain path along the cycle realizes all lengths with savings below `2^k`. -/
theorem longInterval (n k ℓ : ℕ) (G : SimpleGraph (Fin n))
    (hn : shortcutSize k + 2 ≤ n) (hk : 2 ≤ k) (hcyc : cycleGraph n ≤ G)
    (chain : binaryShortcutGraph k →g G) (hchain : ∀ x, (chain x).val = x.val)
    (hlo : n - 2 ^ k + 1 ≤ ℓ) (hhi : ℓ ≤ n) : HasCycleLength G ℓ := by
  let B := shortcutSize k
  let d := ℓ - (n - B)
  have hB : B = 2 ^ k + k - 1 := shortcutSize_eq k
  have hBpos : 0 < B := by omega
  have hlow : k ≤ d := by dsimp [d]; omega
  have hhigh : d < k + 2 ^ k := by dsimp [d]; omega
  obtain ⟨p, hp, hlen, hpBound⟩ := chainPath n k d G (by omega) hk chain hchain hlow hhigh
  obtain ⟨q, hq, hqLen, _⟩ := extendPath hcyc p.reverse hp.reverse
    (by simpa using hpBound) (n - B - 1) (by simp; omega)
  have he : q.length + 1 = ℓ := by
    rw [Walk.length_reverse, hlen] at hqLen
    dsimp [d] at hqLen
    omega
  rw [← he]
  exact closePath q hq (by omega) (hcyc (cycle_wrap_adj (by omega) (by simp; omega) rfl).symm)

/-- The last shortcut and the closing edge give the lower interval of long cycles. -/
theorem shortInterval (n k ℓ : ℕ) (G : SimpleGraph (Fin n))
    (hn : shortcutSize k + 2 ≤ n) (hk : 2 ≤ k) (hcyc : cycleGraph n ≤ G)
    (chain : binaryShortcutGraph k →g G) (hchain : ∀ x, (chain x).val = x.val)
    (hlast : G.Adj ⟨shortcutSize k, by omega⟩ ⟨n - 1, by omega⟩)
    (hlo : k + 2 ≤ ℓ) (hhi : ℓ ≤ k + 2 ^ k + 1) :
    HasCycleLength G ℓ := by
  obtain ⟨p, hp, hlen, hbound⟩ :=
    chainPath n k (ℓ - 2) G (by omega) hk chain hchain (by omega) (by omega)
  have hwrap : G.Adj ⟨n - 1, by omega⟩ ⟨0, by omega⟩ :=
    hcyc (cycle_wrap_adj (by omega) (by simp; omega) rfl)
  have havoid : (⟨n - 1, by omega⟩ : Fin n) ∉ p.support := by
    intro hm
    have hb : n - 1 ≤ shortcutSize k := hbound _ hm
    omega
  have hpath := (Walk.cons_isPath_iff hwrap p).mpr ⟨hp, havoid⟩
  have heq : (Walk.cons hwrap p).length + 1 = ℓ := by
    rw [Walk.length_cons, hlen]
    omega
  rw [← heq]
  exact closePath _ hpath (by omega) hlast

/-- Each of the first two pieces and its shortcut form a cycle. -/
theorem tinyInterval (n k ℓ : ℕ) (G : SimpleGraph (Fin n)) (hk : 2 ≤ k)
    (chain : binaryShortcutGraph k →g G) (hchain : ∀ x, (chain x).val = x.val)
    (hlo : 3 ≤ ℓ) (hhi : ℓ ≤ 4) :
    HasCycleLength G ℓ := by
  obtain ⟨i, hi, hiℓ⟩ : ∃ i : ℕ, i < k ∧ 2 ^ i + 1 + 1 = ℓ := by
    rcases (show ℓ = 3 ∨ ℓ = 4 by omega) with h | h
    · exact ⟨0, by omega, h.symm⟩
    · exact ⟨1, by omega, h.symm⟩
  have hinj : Function.Injective chain := by
    intro x y hxy
    exact Fin.ext ((hchain x).symm.trans ((congrArg Fin.val hxy).trans (hchain y)))
  let p := (shortcutSegmentWalk k i hi true).map chain
  have hp : p.IsPath :=
    Walk.map_isPath_of_injective hinj (shortcutSegmentWalk_isPath k i hi true)
  have hlen : p.length + 1 = ℓ := by
    simpa [p, shortcutSegmentWalk_length] using hiℓ
  rw [← hlen]
  exact closePath p hp (by omega) (chain.map_rel (segment_shortcut_adj k i hi)).symm

end Chain

/-!
# The upper bound by binary shortcuts

Here `k` counts the full pieces before the last piece. The paper counts `k + 1` pieces.
We close the whole path and add one closing chord for each tower prefix of at least four pieces.
-/

section Upper

private def chord (n : ℕ) (hn : 0 < n) (a b : ℕ) : Sym2 (Fin n) :=
  s(cyclePosition n a hn, cyclePosition n b hn)

private def levels (k d : ℕ) : Finset ℕ :=
  (Finset.range d).filter fun i => expTower (i + 2) ≤ k

private def extras (n k d : ℕ) (hn : 0 < n) : Finset (Sym2 (Fin n)) :=
  insert (chord n hn (shortcutSize k) (n - 1))
    (((Finset.range k).image fun i =>
      chord n hn (shortcutBoundary i) (shortcutBoundary (i + 1))) ∪
     ((levels k d).image fun i => chord n hn 0 (shortcutSize (expTower (i + 2)))))

private def augmented (n k d : ℕ) (hn : 0 < n) : SimpleGraph (Fin n) :=
  cycleGraph n ⊔ fromEdgeSet (extras n k d hn : Set (Sym2 (Fin n)))

private lemma extras_card (n k d : ℕ) (hn : 0 < n) :
    (extras n k d hn).card ≤ k + d + 1 := by
  have hlevels : (levels k d).card ≤ d :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range d)
  unfold extras
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_image_le.trans_eq (Finset.card_range _)
  · exact Finset.card_image_le.trans hlevels

private lemma augmented_excess (n k d : ℕ) (hn : 3 ≤ n) :
    excess n (augmented n k d (by omega)) ≤ k + d + 1 := by
  exact (chord_bound hn _).trans (extras_card n k d _)

private lemma chord_adj {n k d : ℕ} {hn : 0 < n} {x y : Fin n}
    (hne : x ≠ y) (hmem : chord n hn x.val y.val ∈ extras n k d hn) :
    (augmented n k d hn).Adj x y := by
  apply Or.inr
  apply (fromEdgeSet_adj (extras n k d hn : Set (Sym2 (Fin n)))).mpr
  have hpos (v : Fin n) : cyclePosition n v.val hn = v :=
    Fin.ext (Nat.mod_eq_of_lt v.isLt)
  exact ⟨Finset.mem_coe.mpr (by simpa only [chord, hpos] using hmem), hne⟩

private lemma last_adj (n k d : ℕ) (hn : shortcutSize k + 2 ≤ n) :
    (augmented n k d (by omega)).Adj ⟨shortcutSize k, by omega⟩ ⟨n - 1, by omega⟩ := by
  apply chord_adj
  · intro heq
    have heq' : shortcutSize k = n - 1 := congrArg Fin.val heq
    omega
  · exact Finset.mem_insert_self _ _

/-- Every full prefix uses edges of the same graph. -/
private def prefixChain (n k d j : ℕ) (hn : shortcutSize k + 2 ≤ n) (hj : j ≤ k) :
    binaryShortcutGraph j →g augmented n k d (by omega) := by
  have hsize : shortcutSize j ≤ shortcutSize k := shortcutBoundary_mono hj
  let f := shortcutEmbedding n j (by omega)
  refine ⟨f, ?_⟩
  intro x y hxy
  have hne : f x ≠ f y :=
    fun e => hxy.ne (shortcutEmbedding_injective n j (by omega) e)
  rcases hxy with h | h | ⟨i, hi, h⟩
  · apply Or.inl
    apply pathGraph_le_cycleGraph
    rw [pathGraph_adj]
    exact Or.inl h
  · apply Or.inl
    apply pathGraph_le_cycleGraph
    rw [pathGraph_adj]
    exact Or.inr h
  · have hadj {v w : ShortcutVertex j} (hne' : f v ≠ f w)
        (hv : v.val = shortcutBoundary i) (hw : w.val = shortcutBoundary (i + 1)) :
        (augmented n k d (by omega)).Adj (f v) (f w) := by
      apply chord_adj hne'
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (hi.trans_le hj),
        by simp only [f, shortcutEmbedding, hv, hw]⟩
    rcases h with ⟨hv, hw⟩ | ⟨hw, hv⟩
    · exact hadj hne hv hw
    · exact (hadj (Ne.symm hne) hw hv).symm

private lemma logStar_gt_two {n : ℕ} (hn : 5 ≤ n) : 2 < logStar n :=
  expTower_strictMono.lt_iff_lt.mp
    (lt_of_lt_of_le (show expTower 2 < n from hn) (le_expTower_logStar n))

/-- The largest tower strictly below `ℓ` gives the required closing chord. -/
private lemma choose_level {n k ℓ : ℕ} (hn : 3 ≤ n) (hkn : k + 1 ≤ Nat.clog 2 n)
    (hlo : 5 ≤ ℓ) (hhi : ℓ ≤ k + 1) :
    ∃ i ∈ levels k (logStar n - 3), expTower (i + 2) + 1 ≤ ℓ ∧
      ℓ ≤ 2 ^ expTower (i + 2) := by
  have hlt := logStar_gt_two hlo
  have hbound : logStar ℓ + 1 ≤ logStar n := by
    rw [← logStar_clog_two_succ (by omega : 2 < n)]
    exact Nat.add_le_add_right (logStar_mono (hhi.trans hkn)) _
  let i := logStar ℓ - 3
  have heq : i + 2 + 1 = logStar ℓ := by dsimp [i]; omega
  have hsmall : expTower (i + 2) < ℓ := by
    by_contra! h
    have := logStar_min_le h
    omega
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
    by omega, ?_⟩
  have h := le_expTower_logStar ℓ
  rw [← heq, expTower] at h
  exact h

private lemma prefix_interval {n k d i ℓ : ℕ} (hn : shortcutSize k + 2 ≤ n)
    (hi : i ∈ levels k d) (hlo : expTower (i + 2) + 1 ≤ ℓ)
    (hhi : ℓ ≤ 2 ^ expTower (i + 2)) :
    HasCycleLength (augmented n k d (by omega)) ℓ := by
  let j := expTower (i + 2)
  have hj : j ≤ k := (Finset.mem_filter.mp hi).2
  have hj2 : 2 ≤ j := le_trans (by omega : 2 ≤ i + 2) (le_expTower _)
  change ℓ ≤ 2 ^ j at hhi
  have hsize : shortcutSize j ≤ shortcutSize k := shortcutBoundary_mono hj
  let G := augmented n k d (by omega)
  let chain := prefixChain n k d j hn hj
  obtain ⟨p, hp, hlen, _⟩ := chainPath n j (ℓ - 1) G (by omega) hj2 chain
    (fun _ => rfl) (by omega) (by omega)
  have hclose : G.Adj ⟨0, by omega⟩ ⟨shortcutSize j, by omega⟩ := by
    apply chord_adj
    · have hpos : 0 < shortcutSize j := by rw [shortcutSize_eq]; omega
      intro heq
      exact hpos.ne (congrArg Fin.val heq)
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have heq : p.length + 1 = ℓ := by omega
  rw [← heq]
  exact closePath p hp (by omega) hclose.symm

private theorem augmented_pancyclic (n k : ℕ) (hk : 2 ≤ k)
    (hfit : shortcutFits n k) (hmax : ¬ shortcutFits n (k + 1))
    (hkn : k + 1 ≤ Nat.clog 2 n) :
    IsPancyclic (augmented n k (logStar n - 3)
      (lt_of_lt_of_le (Nat.succ_pos (2 ^ k + k)) hfit)) := by
  have hf : 2 ^ k + k + 1 ≤ n := hfit
  have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hn : shortcutSize k + 2 ≤ n := by rw [shortcutSize_eq]; omega
  let d := logStar n - 3
  let G := augmented n k d (by omega)
  let chain := prefixChain n k d k hn le_rfl
  have hcyc : cycleGraph n ≤ G := le_sup_left
  have hchain : ∀ x, (chain x).val = x.val := fun _ => rfl
  intro ℓ hlo hhi
  have hℓ : ℓ ≤ n := by simpa using hhi
  by_cases ht : ℓ ≤ 4
  · exact tinyInterval n k ℓ G hk chain hchain hlo ht
  by_cases hs : ℓ ≤ k + 1
  · obtain ⟨i, hi, hl, hu⟩ := choose_level (by omega) hkn (by omega) hs
    exact prefix_interval hn hi hl hu
  by_cases hm : ℓ ≤ k + 2 ^ k + 1
  · exact shortInterval n k ℓ G hn hk hcyc chain hchain (last_adj n k d hn) (by omega) hm
  have hnmax := shortcut_maximal_rounding hmax
  rw [pow_succ] at hnmax
  exact longInterval n k ℓ G hn hk hcyc chain hchain (by omega) hℓ

/-- The upper bound holds for every admissible order. -/
theorem upper (n : ℕ) (hn : 3 ≤ n) :
    Problem1016.h n + 3 ≤ Nat.clog 2 n + Extremal.logStar n := by
  by_cases hsmall : n ≤ 6
  · exact upper_small n hn hsmall
  obtain ⟨k, hk, hfit, hmax⟩ := exists_maximal_shortcut_k (by omega : 7 ≤ n)
  have hkn : k + 1 ≤ Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (show 2 ^ k < n by unfold shortcutFits at hfit; omega)
  have hstar := logStar_gt_two (by omega : 5 ≤ n)
  have hpan := augmented_pancyclic n k hk hfit hmax hkn
  have hex := (h_le_excess_of_isPancyclic n _ hpan).trans
    (augmented_excess n k (logStar n - 3) hn)
  omega

end Upper

end Erdos1016.Direct
