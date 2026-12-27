import Erdos1016.Pancyclic.Supporting.Circuits

/-! # Selecting circuits with at most one shared parity constraint -/

set_option autoImplicit false
noncomputable section
namespace Erdos1016.Direct

section Residual

variable (J : FiniteMultiGraph) (B : Finset J.Edge) (S : Finset (Finset J.Edge))

/-- Deleted labels become loops. This keeps all vertex and edge types fixed. -/
def residual : FiniteMultiGraph where
  vertexCount := J.vertexCount
  edgeCount := J.edgeCount
  src := J.src
  dst e := if e ∈ B ∪ S.biUnion id then J.src e else J.dst e

def touches (C : Finset J.Edge) (c : (residual J B S).ConnectedComponent) : Prop :=
  ∃ v ∈ verts J C, (residual J B S).componentOf v = c

def shared : Finset (residual J B S).ConnectedComponent := by
  classical
  exact Finset.univ.filter fun c =>
    ∃ C ∈ S, ∃ D ∈ S, C ≠ D ∧ touches J B S C c ∧ touches J B S D c

def sharedAt (C : Finset J.Edge) : Finset (residual J B S).ConnectedComponent := by
  classical
  exact (shared J B S).filter (touches J B S C)

def canExtend (C : Finset J.Edge) (z : J.EdgeWord) : Prop :=
  ∃ v ∈ J.CycleSpace, (∀ e ∈ B, v e = 0) ∧
    (∀ e ∈ C, v e = z e) ∧ ∀ D ∈ S, D ≠ C → ∀ e ∈ D, v e = 0

end Residual

section SelectCount

/-- The two bounds control shared components, first quadratically and then linearly. -/
private theorem select_step {N L n t u d m : ℕ} (hN : 8*L ≤ N) (hL : 0 < L)
    (hm : m * (16 * L) ≤ N) (ht : t * N ≤ (n+1)*N + (n+1)^2 * L)
    (hb : n + 1 ≤ 4*m → t + 2*m ≤ 2*(n+1))
    (hd : 3 ≤ d) (hi : 2*t ≤ (n+1)*d) (hu : u+d ≤ t+1) :
    u * N ≤ n*N + n^2 * L ∧ (n ≤ 4*m → u + 2*m ≤ 2*n) := by
  have hn : 1 ≤ n := by
    by_contra! h
    have he : n = 0 := by omega
    subst n
    have : 2*N ≤ t*N := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hu' : u * N ≤ n*N + n^2*L := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
    have hh := Nat.mul_le_mul_left (n-1) ht
    have hh' := Nat.sub_add_cancel hn
    have hx := Nat.mul_le_mul_right N (Nat.mul_le_mul_left (n+1) hu)
    have hy := Nat.mul_le_mul_right N hi
    generalize (n - 1) = r at hh hh'
    subst n
    linarith only [hh, hx, hy, Nat.zero_le L, Nat.zero_le (r*L)]
  refine ⟨hu', fun h => ?_⟩
  by_cases hsmall : n + 1 ≤ 4*m
  · specialize hb hsmall
    omega
  have he : n = 4*m := by omega
  subst n
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N by omega)
  linarith only [hu', Nat.mul_le_mul_left m hm, Nat.zero_le (m*N)]

theorem select_count {α : Type} (A : Finset α) (L : ℕ) (hL : 0 < L) (hN : 8*L ≤ A.card)
    (s : Finset α → ℕ) (ok : Finset α → Prop) (h0 : s A ≤ A.card * L)
    (hstep : ∀ S ⊆ A, ¬ ok S → ∃ S' ⊆ S, S'.card + 1 = S.card ∧
      ∃ d : ℕ, 3 ≤ d ∧ 2 * s S ≤ S.card * d ∧ s S' + d ≤ s S + 1) :
    ∃ S ⊆ A, A.card / (16*L) ≤ S.card ∧ ok S := by
  let m := A.card / (16*L)
  have hm : m * (16*L) ≤ A.card := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  suffices go : ∀ S ⊆ A, s S * A.card ≤ S.card * A.card + S.card^2 * L →
      (S.card ≤ 4*m → s S + 2*m ≤ 2*S.card) → ∃ S ⊆ A, m ≤ S.card ∧ ok S by
    apply go A (Finset.Subset.refl A)
    · linarith only [Nat.mul_le_mul_right A.card h0, Nat.zero_le (A.card*A.card)]
    · intro h
      have : m * 16 ≤ A.card := (Nat.mul_le_mul_left m (show 16 ≤ 16*L by omega)).trans hm
      omega
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS ht hb
    by_cases h : ok S
    · refine ⟨S, hS, ?_, h⟩
      by_cases h' : S.card ≤ 4*m
      · specialize hb h'
        omega
      · omega
    obtain ⟨R, hR, hr, d, hd, hi, hu⟩ := hstep S hS h
    rw [← hr] at ht hb hi
    have hnext := select_step hN hL hm ht hb hd hi hu
    exact ih R ⟨hR, fun h => by have := Finset.card_le_card h; omega⟩ (hR.trans hS) hnext.1 hnext.2

end SelectCount

section Selection
open Finset SimpleGraph
variable (J : FiniteMultiGraph) (B : Finset J.Edge) (S : Finset (Finset J.Edge))

/-- Count incidences with shared components from both sides. -/
private theorem incidence :
    2 * (shared J B S).card ≤ ∑ C ∈ S, (sharedAt J B S C).card := by
  classical
  simp only [sharedAt, card_eq_sum_ones, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro c hc
  obtain ⟨C,hC,D,hD,ne,u,v⟩ := (mem_filter.mp hc).2
  rw [← sum_filter, ← card_eq_sum_ones, mul_one]
  have hsub : {C,D} ⊆ S.filter (fun C => touches J B S C c) :=
    insert_subset (mem_filter.mpr ⟨hC,u⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hD,v⟩))
  simpa only [card_pair ne] using card_le_card hsub

private theorem init_shared {P L} (ha : Packing J P L S) : (shared J B S).card ≤ S.card * L := by
  classical
  have h := calc
    2 * (shared J B S).card ≤ _ := incidence J B S
    _ ≤ ∑ _ ∈ S, 2 * L := by
      apply sum_le_sum
      intro C hC
      have hs : sharedAt J B S C ⊆ (verts J C).image (residual J B S).componentOf := by
        intro c hc
        exact mem_image.mpr (mem_filter.mp hc).2
      refine (card_le_card hs).trans (card_image_le.trans ?_)
      exact (card_union_le _ _).trans
        ((Nat.add_le_add card_image_le card_image_le).trans (by
          rw [two_mul]; exact Nat.add_le_add (ha.1 C hC).2.1 (ha.1 C hC).2.1))
    _ = 2 * (S.card * L) := by simp [mul_left_comm]
  omega

private theorem adj_res {u v : J.Vertex} :
    (residual J B S).toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ e, e ∉ B ∪ S.biUnion id ∧
      ((J.src e = u ∧ J.dst e = v) ∨ (J.src e = v ∧ J.dst e = u)) := by
  constructor
  · rintro ⟨ne,e,h⟩
    refine ⟨ne,e,?_⟩
    by_cases he : e ∈ B ∪ S.biUnion id
    · simp only [residual, if_pos he] at h
      rcases h with h | h
      · exact (ne (h.1.symm.trans h.2)).elim
      · exact (ne (h.2.symm.trans h.1)).elim
    · exact ⟨he, by simpa only [residual, if_neg he] using h⟩
  · rintro ⟨ne,e,he,h⟩
    exact ⟨ne,e,by simpa only [residual, if_neg he] using h⟩

/-- Restoring a cycle merges all shared components that meet it. -/
private theorem restore {P L} (hB : verts J B ⊆ P) (ha : Packing J P L S)
    (C : Finset J.Edge) (hC : C ∈ S) :
    (shared J B (S.erase C)).card + (sharedAt J B S C).card ≤ (shared J B S).card + 1 := by
  classical
  let G := residual J B S
  let H := residual J B (S.erase C)
  have hverts {D : Finset J.Edge} {e} (he : e ∈ D) : J.src e ∈ verts J D :=
    mem_union_left _ (mem_image_of_mem _ he)
  have hfree {e} (he : e ∈ C) : e ∉ B ∪ (S.erase C).biUnion id := by
    intro h
    rcases mem_union.mp h with heB | h'
    · exact disjoint_left.mp (ha.1 C hC).2.2 (hverts he) (hB (hverts heB))
    obtain ⟨D,hD,hed⟩ := mem_biUnion.mp h'
    exact disjoint_left.mp (ha.2 (mem_of_mem_erase hD) hC (ne_of_mem_erase hD))
      (hverts hed) (hverts he)
  obtain ⟨e,he⟩ := (ha.1 C hC).1.1
  let c₀ := H.componentOf (J.src e)
  have hhub (u : J.Vertex) (hu : u ∈ verts J C) : H.componentOf u = c₀ := by
    let φ : ((J.selectedGraph (fun f => if f ∈ C then 1 else 0)).induce
        (↑(verts J C) : Set J.Vertex)) →g H.toSimpleGraph :=
      { toFun := Subtype.val
        map_rel' := by
          rintro a b ⟨ne,f,hf,hends⟩
          exact (adj_res _ _ _).mpr ⟨ne,f,hfree (by simpa using hf),hends⟩ }
    exact ConnectedComponent.sound (((ha.1 C hC).1.2.2.preconnected
      ⟨u,hu⟩ ⟨J.src e,hverts he⟩).map φ)
  let ψ : G.toSimpleGraph →g H.toSimpleGraph :=
    { toFun := id
      map_rel' := by
        intro a b h
        obtain ⟨ne,f,hf,hends⟩ := (adj_res _ _ _).mp h
        exact (adj_res _ _ _).mpr ⟨ne,f,fun h' => hf
          (union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left id
            (erase_subset _ _)) h'),hends⟩ }
  -- Away from the merged component, every remaining path already existed.
  have hs : shared J B (S.erase C) ⊆ insert c₀
      ((shared J B S \ sharedAt J B S C).image (ConnectedComponent.map ψ)) := by
    intro c hc
    by_cases hc₀ : c = c₀
    · exact mem_insert.mpr (Or.inl hc₀)
    let φ : H.toSimpleGraph.induce c.supp →g G.toSimpleGraph :=
      { toFun := Subtype.val
        map_rel' := by
          intro a b h
          obtain ⟨ne,f,hf,hends⟩ := (adj_res J B (S.erase C) (u:=a.val) (v:=b.val)).mp h
          refine (adj_res _ _ _).mpr ⟨ne,f,?_,hends⟩
          intro hrem
          rcases mem_union.mp hrem with hfB | hr
          · exact hf (mem_union_left _ hfB)
          obtain ⟨D,hD,hfd⟩ := mem_biUnion.mp hr
          by_cases hDC : D = C
          · subst D
            have hfc := hhub _ (hverts hfd)
            apply hc₀
            rcases hends with h | h
            · rw [h.1] at hfc
              exact (show H.componentOf a.val = c from a.property).symm.trans hfc
            · rw [h.1] at hfc
              exact (show H.componentOf b.val = c from b.property).symm.trans hfc
          exact hf (mem_union_right _ (mem_biUnion.mpr ⟨D,mem_erase.mpr ⟨hDC,hD⟩,hfd⟩)) }
    obtain ⟨D,hD,F,hF,hne,⟨u,hu,huc⟩,v,hv,hvc⟩ := (mem_filter.mp hc).2
    have heq : G.componentOf v = G.componentOf u :=
      ConnectedComponent.sound ((c.connected_induce_supp.preconnected ⟨v,hvc⟩ ⟨u,huc⟩).map φ)
    refine mem_insert_of_mem (mem_image.mpr ⟨G.componentOf u,mem_sdiff.mpr ⟨?_,?_⟩,huc⟩)
    · exact mem_filter.mpr ⟨mem_univ _,D,mem_of_mem_erase hD,F,mem_of_mem_erase hF,hne,
        ⟨u,hu,rfl⟩,v,hv,heq⟩
    · intro h
      obtain ⟨w,hw,hwu⟩ := (mem_filter.mp h).2
      have hx : H.componentOf w = H.componentOf u := congrArg (ConnectedComponent.map ψ) hwu
      exact hc₀ (huc.symm.trans (hx.symm.trans (hhub w hw)))
  have hcard := (card_le_card hs).trans (card_insert_le _ _)
  have hi := card_image_le (s := shared J B S \ sharedAt J B S C)
    (f := ConnectedComponent.map ψ)
  have has : sharedAt J B S C ⊆ shared J B S := filter_subset _ _
  rw [card_sdiff has] at hi
  have := card_le_card has
  omega

/-- Retain cycles that each meet at most two shared components. -/
theorem select_cycles (P : Finset J.Vertex) (hB : verts J B ⊆ P)
    (A : Finset (Finset J.Edge)) (L : ℕ) (hL : 0 < L) (hN : 8*L ≤ A.card)
    (ha : Packing J P L A) :
    ∃ S ⊆ A, A.card / (16*L) ≤ S.card ∧ ∀ C ∈ S, (sharedAt J B S C).card ≤ 2 := by
  classical
  apply select_count A L hL hN (fun S => (shared J B S).card)
    (fun S => ∀ C ∈ S, (sharedAt J B S C).card ≤ 2) (init_shared J B A ha)
  intro T hT hbad
  push_neg at hbad
  obtain ⟨D,hD,hd⟩ := hbad
  obtain ⟨C,hC,hmax⟩ := T.exists_max_image (fun C => (sharedAt J B T C).card) ⟨D,hD⟩
  refine ⟨T.erase C,erase_subset _ _,card_erase_add_one hC,
    (sharedAt J B T C).card,hd.trans_le (hmax D hD),?_,?_⟩
  · exact (incidence J B T).trans (by
      simpa using sum_le_sum (s:=T) (fun E hE => hmax E hE))
  · exact restore J B T hB ⟨fun D h => ha.1 D (hT h),ha.2.mono hT⟩ C hC

end Selection

section Extend

open Finset

/-- A zero-sum vector with at most two possible nonzero coordinates
is determined by its value at either coordinate. -/
private theorem one_bit {V I : Type} [AddCommGroup V] [Finite V] [Fintype I]
    (A : Finset I) (ha : A.card ≤ 2) (f : V → I → F₂)
    (hsub : ∀ x y, f (x - y) = f x - f y)
    (hsupp : ∀ x, ∀ c ∉ A, f x c = 0) (htot : ∀ x, ∑ c, f x c = 0)
    (p : V → Prop) (hp : ∀ x, f x = 0 → p x) :
    Nat.card V ≤ 2 * Nat.card {x // p x} := by
  classical
  by_cases h : A.Nonempty
  · obtain ⟨a, ha'⟩ := h
    let g : V → F₂ := fun x => f x a
    have hd (x y : V) (he : g x = g y) : p (x - y) := by
      apply hp
      have hzero (c) (hc : c ∉ A.erase a) : f (x-y) c = 0 := by
        by_cases hca : c = a
        · subst c
          rw [hsub, Pi.sub_apply, sub_eq_zero]
          exact he
        exact hsupp _ _ fun hc' => hc (mem_erase.mpr ⟨hca, hc'⟩)
      funext c
      by_cases hc : c ∈ A.erase a
      · have hcard : (A.erase a).card ≤ 1 := by rw [card_erase_of_mem ha']; omega
        rw [Pi.zero_apply, ← htot (x-y), sum_eq_single_of_mem c (mem_univ c)]
        exact fun d _ hdc => hzero d fun hd' => hdc (card_le_one.mp hcard d hd' c hc)
      exact hzero c hc
    let enc : V → F₂ × {x // p x} := fun x =>
      ⟨g x, x - Function.invFun g (g x), hd _ _ (Function.invFun_eq ⟨x, rfl⟩).symm⟩
    have hinj : Function.Injective enc := by
      intro x y hxy
      have h₁ : g x = g y := congrArg Prod.fst hxy
      have h₂ : x - Function.invFun g (g x) = y - Function.invFun g (g y) :=
        congrArg (fun z => z.2.val) hxy
      rw [h₁] at h₂
      exact sub_left_injective h₂
    have hcard : Nat.card F₂ = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [Nat.card_prod, hcard] using Nat.card_le_card_of_injective enc hinj
  · have hfull (x) : p x := hp x (funext fun c => hsupp x c fun hc => h ⟨c, hc⟩)
    have hle : Nat.card V ≤ Nat.card {x // p x} :=
      Nat.card_le_card_of_injective (fun x => (⟨x, hfull x⟩ : {x // p x}))
        (fun _ _ e => congrArg Subtype.val e)
    omega

variable (J : FiniteMultiGraph) (B : Finset J.Edge) (S : Finset (Finset J.Edge))

private theorem residual_boundary (x : J.EdgeWord) :
    (residual J B S).boundary x =
      J.boundary (x - J.restrictEdges (B ∪ S.biUnion id) x) := by
  funext v
  dsimp only [FiniteMultiGraph.boundary, LinearMap.coe_mk, AddHom.coe_mk]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ B ∪ S.biUnion id
  · simp only [residual, he, if_true, FiniteMultiGraph.restrictEdges, Pi.sub_apply, sub_self,
      ite_self, add_zero]
    rw [← two_mul, show (2 : F₂) = 0 by decide, zero_mul]
  · simp only [residual, he, if_false, FiniteMultiGraph.restrictEdges, Pi.sub_apply, sub_zero]

private theorem zero_away (C : Finset J.Edge) (hc : C ∈ S)
    (z : J.EdgeWord) (hz : J.boundary z = 0) (hb : ∀ e ∈ B, z e = 0)
    (c : (residual J B S).ConnectedComponent) (h : c ∉ sharedAt J B S C) :
    (residual J B S).componentTotalMap (J.boundary (J.restrictEdges C z)) c = 0 := by
  classical
  let R := residual J B S
  let D := B ∪ S.biUnion id
  let y := if touches J B S C c then J.restrictEdges D z else 0
  have hloc (e : J.Edge)
      (hinc : R.componentOf (J.src e) = c ∨ R.componentOf (J.dst e) = c) :
      J.restrictEdges C z e = y e := by
    have touch (K : Finset J.Edge) (he : e ∈ K) : touches J B S K c := by
      rcases hinc with h1|h2
      · exact ⟨_, mem_union_left _ (mem_image_of_mem J.src he), h1⟩
      · exact ⟨_, mem_union_right _ (mem_image_of_mem J.dst he), h2⟩
    by_cases he : e ∈ C
    · have hd : e ∈ D := mem_union_right _ (mem_biUnion.mpr ⟨C, hc, he⟩)
      simp [y, FiniteMultiGraph.restrictEdges, touch C he, hd, he]
    rw [FiniteMultiGraph.restrictEdges, if_neg he]
    unfold y
    split_ifs with ht
    · rw [FiniteMultiGraph.restrictEdges]
      split_ifs with hd
      · rcases mem_union.mp hd with hB | hD
        · exact (hb e hB).symm
        obtain ⟨K, hK, heK⟩ := mem_biUnion.mp hD
        have hne : C ≠ K := fun hCK => he (hCK.symm ▸ (show e ∈ K from heK))
        exact (h (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_univ _, C, hc, K, hK, hne, ht, touch K heK⟩, ht⟩)).elim
      · rfl
    · rfl
  have hy : R.componentTotalMap (J.boundary y) c = 0 := by
    unfold y
    split_ifs
    · have hz' := (residual J B S).boundary_componentDemandSum z c
      rw [residual_boundary, map_sub, hz, zero_sub] at hz'
      change R.componentTotalMap (-(J.boundary (J.restrictEdges D z))) c = 0 at hz'
      simpa only [map_neg, Pi.neg_apply, neg_eq_zero] using hz'
    · simp
  rw [← hy]
  dsimp only [FiniteMultiGraph.componentTotalMap, FiniteMultiGraph.componentDemandSum,
    FiniteMultiGraph.boundary, LinearMap.coe_mk, AddHom.coe_mk]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro e _
  by_cases hs : J.src e = v.val
  · rw [hloc e (Or.inl (hs.symm ▸ v.2))]
  by_cases hd : J.dst e = v.val
  · rw [hloc e (Or.inr (hd.symm ▸ v.2))]
  simp [hs, hd]

theorem half_extend (J : FiniteMultiGraph) (B : Finset J.Edge) (U : Submodule F₂ J.EdgeWord)
    (hU : U ≤ J.CycleSpace) (hz : ∀ x ∈ U, ∀ e ∈ B, x e = 0) (P : Finset J.Vertex)
    (hB : verts J B ⊆ P) (S : Finset (Finset J.Edge)) (L : ℕ) (ha : Packing J P L S)
    (C : Finset J.Edge) (hc : C ∈ S) (hs : (sharedAt J B S C).card ≤ 2) :
    Nat.card U ≤ 2 * Nat.card {z : U // canExtend J B S C z.val} := by
  classical
  let R := residual J B S
  apply one_bit _ hs (fun z : U => R.componentTotalMap (J.boundary (J.restrictEdges C z.val)))
  · intro x y
    have hxy : J.restrictEdges C (x-y).val = J.restrictEdges C x.val - J.restrictEdges C y.val := by
      funext e
      by_cases he : e ∈ C <;> simp [FiniteMultiGraph.restrictEdges, he]
    rw [hxy, map_sub, map_sub]
  · exact fun z => zero_away J B S C hc _ (hU z.2) (hz _ z.2)
  · intro z
    have tot (G : FiniteMultiGraph) (d : G.Demand) :
        (∑ c, G.componentTotalMap d c) = ∑ v, d v := by
      refine Eq.trans ?_ (Fintype.sum_fiberwise G.componentOf d)
      apply sum_congr rfl
      intro c _
      apply sum_congr _ (fun _ _ => rfl)
      exact congrArg (@Finset.univ (G.ComponentVertex c)) (Subsingleton.elim _ _)
    let d := J.boundary (J.restrictEdges C z.val)
    refine (tot R d).trans ((tot J d).symm.trans ?_)
    exact sum_eq_zero fun c _ => J.boundary_componentDemandSum (J.restrictEdges C z.val) c
  intro z h
  let D := B ∪ S.biUnion id
  obtain ⟨y, hy⟩ := (residual J B S).componentEven_mem_range
    (J.boundary (J.restrictEdges C z.val)) (fun c => congrFun h c)
  change J.EdgeWord at y
  rw [residual_boundary] at hy
  refine ⟨J.restrictEdges C z.val - (y - J.restrictEdges D y), ?_, ?_⟩
  · change J.boundary _ = 0
    rw [map_sub, hy, sub_self]
  have key (e : J.Edge) (he : e ∈ D) :
      (J.restrictEdges C z.val - (y - J.restrictEdges D y)) e = J.restrictEdges C z.val e := by
    simp only [Pi.sub_apply, FiniteMultiGraph.restrictEdges, he, if_true, sub_self, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [key e (mem_union_left _ he)]
    have hnot : e ∉ C := fun heC => disjoint_left.mp (ha.1 C hc).2.2
      (mem_union_left _ (mem_image_of_mem J.src heC)) (hB (mem_union_left _ (mem_image_of_mem J.src he)))
    simp [FiniteMultiGraph.restrictEdges, hnot]
  · intro e he
    rw [key e (mem_union_right _ (mem_biUnion.mpr ⟨C, hc, he⟩))]
    simp [FiniteMultiGraph.restrictEdges, he]
  · intro K hK hne e he
    rw [key e (mem_union_right _ (mem_biUnion.mpr ⟨K, hK, he⟩))]
    have hnot : e ∉ C := fun heC => disjoint_left.mp (ha.2 hK hc hne)
      (mem_union_left _ (mem_image_of_mem J.src he))
      (mem_union_left _ (mem_image_of_mem J.src heC))
    simp [FiniteMultiGraph.restrictEdges, hnot]

end Extend

end Erdos1016.Direct
