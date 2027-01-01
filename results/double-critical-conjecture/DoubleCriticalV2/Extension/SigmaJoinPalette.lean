module

public import DoubleCritical.ProductGraph
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! Complete joins of genuinely heterogeneous finite factors. Unlike
the homogeneous copyJoin, neither carrier types nor chromatic numbers
are assumed equal. -/
@[expose] public section
namespace DoubleCritical.V2

open scoped BigOperators

def sigmaJoin {I : Type*} {V : I → Type*} (F : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i,V i) where
  Adj x y := x.1 ≠ y.1 ∨ ∃ e : x.1 = y.1, (F y.1).Adj (e ▸ x.2) y.2
  symm := by
    constructor
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases h with h|⟨e,h⟩
    · exact Or.inl (Ne.symm h)
    · change i = j at e
      subst j
      exact Or.inr ⟨rfl,(F i).adj_symm h⟩
  loopless := by
    constructor
    rintro ⟨i,x⟩ h
    rcases h with h|⟨e,h⟩
    · exact h rfl
    · exact (F i).loopless.irrefl x h

theorem sigmaJoin_adj_same {I : Type*} {V : I → Type*}
    (F : ∀ i, SimpleGraph (V i)) (i : I) (x y : V i) :
    (sigmaJoin F).Adj ⟨i,x⟩ ⟨i,y⟩ ↔ (F i).Adj x y := by
  constructor
  · rintro (h|⟨e,h⟩)
    · exact False.elim (h rfl)
    · exact h
  · intro h
    exact Or.inr ⟨rfl,h⟩

theorem sigmaJoin_adj_cross {I : Type*} {V : I → Type*}
    (F : ∀ i, SimpleGraph (V i)) {i j : I} (x : V i) (y : V j)
    (hne : i≠j) : (sigmaJoin F).Adj ⟨i,x⟩ ⟨j,y⟩ :=
  Or.inl hne

def sigmaRestrict {I : Type*} {V : I → Type*} {K : Type*}
    {F : ∀ i, SimpleGraph (V i)} (C : (sigmaJoin F).Coloring K) (i : I) :
    (F i).Coloring K :=
  SimpleGraph.Coloring.mk (fun x => C ⟨i,x⟩)
    (fun h => C.valid ((sigmaJoin_adj_same F i _ _).mpr h))

def sigmaTaggedColoring {I : Type*} {V K : I → Type*}
    {F : ∀ i, SimpleGraph (V i)} (C : ∀ i, (F i).Coloring (K i)) :
    (sigmaJoin F).Coloring (Σ i,K i) :=
  SimpleGraph.Coloring.mk (fun x => ⟨x.1,C x.1 x.2⟩) (by
    rintro ⟨i,x⟩ ⟨j,y⟩ ha hc
    have hij : i=j := congrArg Sigma.fst hc
    subst j
    exact (C i).valid ((sigmaJoin_adj_same F i x y).mp ha)
      (eq_of_heq (Sigma.mk.inj_iff.mp hc).2))

def sigmaPalette {I : Type*} {V : I → Type*} {K : Type*}
    [∀ i,Fintype (V i)] [DecidableEq K]
    {F : ∀ i, SimpleGraph (V i)} (C : (sigmaJoin F).Coloring K) (i : I) :
    Finset K :=
  Finset.univ.image (sigmaRestrict C i)

theorem sigmaPalettes_disjoint {I : Type*} {V : I → Type*} {K : Type*}
    [∀ i,Fintype (V i)] [DecidableEq K]
    {F : ∀ i, SimpleGraph (V i)} (C : (sigmaJoin F).Coloring K)
    {i j : I} (hne : i≠j) : Disjoint (sigmaPalette C i) (sigmaPalette C j) := by
  apply Finset.disjoint_left.mpr
  intro c hi hj
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hi
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hj
  exact C.valid (sigmaJoin_adj_cross F x y hne) (hx.trans hy.symm)

theorem chi_sigmaJoin {I : Type*} {V : I → Type*}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i, SimpleGraph (V i)) :
    chi (sigmaJoin F) = ∑ i,chi (F i) := by
  classical
  apply le_antisymm
  · let C : ∀ i,(F i).Coloring (Fin (chi (F i))) :=
      fun i => Classical.choice (colorable_chi (F i))
    have hc := chi_le_of_coloring (sigmaJoin F) (sigmaTaggedColoring C)
    simpa only [Fintype.card_sigma,Fintype.card_fin] using hc
  · obtain ⟨C⟩ := colorable_chi (sigmaJoin F)
    have hl i : chi (F i) ≤ (sigmaPalette C i).card :=
      chi_le_used_palette (F i) (sigmaRestrict C i)
    have hp : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint (sigmaPalette C) := by
      intro i _ j _ hne
      exact sigmaPalettes_disjoint C hne
    have hu := Finset.card_biUnion (s:= (Finset.univ : Finset I)) hp
    have hc := Finset.card_le_univ ((Finset.univ : Finset I).biUnion (sigmaPalette C))
    rw [hu,Fintype.card_fin] at hc
    exact (Finset.sum_le_sum (fun i _ => hl i)).trans hc

/-- Every global optimum has exactly the optimal local palette cardinal
in every factor, including an empty factor. -/
theorem optimal_sigma_palette {I : Type*} {V : I → Type*}
    [Fintype I] [∀ i,Fintype (V i)] {F : ∀ i, SimpleGraph (V i)}
    (C : (sigmaJoin F).Coloring (Fin (chi (sigmaJoin F)))) (i : I) :
    (sigmaPalette C i).card = chi (F i) := by
  classical
  have hl (j : I) : chi (F j) ≤ (sigmaPalette C j).card :=
    chi_le_used_palette (F j) (sigmaRestrict C j)
  have hp : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint (sigmaPalette C) := by
    intro j _ k _ hne
    exact sigmaPalettes_disjoint C hne
  have hu := Finset.card_biUnion (s:= (Finset.univ : Finset I)) hp
  have hc := Finset.card_le_univ ((Finset.univ : Finset I).biUnion (sigmaPalette C))
  rw [hu,Fintype.card_fin] at hc
  have hc' := hc.trans_eq (chi_sigmaJoin F)
  apply le_antisymm _ (hl i)
  by_contra hn
  have hs : (∑ j ∈ (Finset.univ : Finset I).erase i,chi (F j)) ≤
      ∑ j ∈ (Finset.univ : Finset I).erase i,(sigmaPalette C j).card :=
    Finset.sum_le_sum (fun j _ => hl j)
  have he₁ := Finset.sum_erase_add (Finset.univ : Finset I)
    (fun j => chi (F j)) (Finset.mem_univ i)
  have he₂ := Finset.sum_erase_add (Finset.univ : Finset I)
    (fun j => (sigmaPalette C j).card) (Finset.mem_univ i)
  omega

/-- Relabel the used palette, without changing which two old vertices
are in the same class. Requests and blocking are thus preserved. -/
theorem sigma_local_optimum {I : Type*} {V : I → Type*}
    [Fintype I] [∀ i,Fintype (V i)] {F : ∀ i, SimpleGraph (V i)}
    (C : (sigmaJoin F).Coloring (Fin (chi (sigmaJoin F)))) (i : I) :
    ∃ D : (F i).Coloring (Fin (chi (F i))), ∀ x y : V i,
      D x = D y ↔ C ⟨i,x⟩ = C ⟨i,y⟩ := by
  classical
  let A := sigmaPalette C i
  let D₀ : (F i).Coloring A := SimpleGraph.Coloring.mk
    (fun x => ⟨C ⟨i,x⟩,Finset.mem_image.mpr ⟨x,Finset.mem_univ x,rfl⟩⟩)
    (fun h he => C.valid ((sigmaJoin_adj_same F i _ _).mpr h)
      (congrArg Subtype.val he))
  let e : A ≃ Fin (chi (F i)) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]
      exact optimal_sigma_palette C i)
  let D := (F i).recolorOfEquiv e D₀
  refine ⟨D,?_⟩
  intro x y
  change e (D₀ x) = e (D₀ y) ↔ _
  constructor
  · intro h
    exact congrArg Subtype.val (e.injective h)
  · intro h
    exact congrArg e (Subtype.ext h)

/-- A global old color is blocked if its actual representative's factor
contains an adjacent vertex in the very same class. -/
theorem sigma_blocked_of_factor_classes {I : Type*} {V : I → Type*}
    [Fintype I] [∀ i,Fintype (V i)] {F : ∀ i, SimpleGraph (V i)}
    {A : Type*} (N : A → Set (Σ i,V i)) (a : A)
    (C : (sigmaJoin F).Coloring (Fin (chi (sigmaJoin F))))
    (h : ∀ i (x : V i), ∃ y : V i, (⟨i,y⟩ : Σ j,V j) ∈ N a ∧
      C ⟨i,y⟩=C ⟨i,x⟩) : Blocked C N a := by
  intro c
  obtain ⟨⟨i,x⟩,hx⟩ := optimal_surjective (sigmaJoin F) C c
  obtain ⟨y,hy,he⟩ := h i x
  exact ⟨⟨i,y⟩,hy,he.trans hx⟩

end DoubleCritical.V2
