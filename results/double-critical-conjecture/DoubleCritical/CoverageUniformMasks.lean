module

public import DoubleCritical.IndependentExposure
public import Mathlib.Logic.Equiv.Fintype

/-! # Uniform fixed-cardinality subsets from full-name permutations.
For each fixed list of names, pull the names back through a uniform
permutation. All equal-size subsets have equally large literal fibers.
The same holds over the Cartesian product of independent coordinates.
This is the exact combinatorial equivalence required before replacing
uniform subsets by independent marking conditioned on their counts. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
noncomputable section
variable {B : Type*} [Fintype B] [DecidableEq B]

def pullbackMask (S : Finset B) (σ : Equiv.Perm B) : Finset B :=
  S.map σ.symm.toEmbedding

omit [Fintype B] [DecidableEq B] in
theorem mem_pullbackMask (S : Finset B) (σ : Equiv.Perm B) (x : B) :
    x∈pullbackMask S σ ↔ σ x∈S := by
  rw [pullbackMask,Finset.mem_map_equiv,Equiv.symm_symm]

omit [Fintype B] [DecidableEq B] in
theorem pullbackMask_card (S : Finset B) (σ : Equiv.Perm B) :
    (pullbackMask S σ).card=S.card := by simp [pullbackMask]

/-- Explicit precomposition bijection between two mask fibers. -/
noncomputable def pullbackFiberEquiv (S T U : Finset B) (hc : T.card=U.card) :
    {σ : Equiv.Perm B // pullbackMask S σ=T} ≃
      {σ : Equiv.Perm B // pullbackMask S σ=U} := by
  classical
  let τ : Equiv.Perm B := Classical.choose (Equiv.Perm.exists_map_finset_eq T U hc)
  have hτ : T.map τ.toEmbedding=U :=
    Classical.choose_spec (Equiv.Perm.exists_map_finset_eq T U hc)
  let e : Equiv.Perm B ≃ Equiv.Perm B :=
    {toFun:=fun σ=>τ.symm.trans σ,invFun:=fun σ=>τ.trans σ,
      left_inv:=by intro σ; ext x; simp,
      right_inv:=by intro σ; ext x; simp}
  apply Equiv.subtypeEquiv e
  intro σ
  have hmem (x : B) : τ.symm x∈T ↔ x∈U := by
    rw [←hτ,Finset.mem_map_equiv]
  constructor
  · intro hs
    ext x
    rw [mem_pullbackMask,←hmem,←hs,mem_pullbackMask]
    rfl
  · intro hs
    ext x
    have he := Finset.ext_iff.mp hs (τ x)
    rw [mem_pullbackMask] at he ⊢
    change σ (τ.symm (τ x))∈S ↔ τ x∈U at he
    rw [Equiv.symm_apply_apply] at he
    have ht : τ x∈U ↔ x∈T := by
      simpa only [Equiv.symm_apply_apply] using (hmem (τ x)).symm
    exact he.trans ht

noncomputable def maskFiberCount (S : Finset B) : ℕ :=
  Fintype.card {σ : Equiv.Perm B // pullbackMask S σ=S}

theorem pullback_fiber_count (S T : Finset B) (hc : T.card=S.card) :
    Fintype.card {σ : Equiv.Perm B // pullbackMask S σ=T}=maskFiberCount S :=
  Fintype.card_congr (pullbackFiberEquiv S T S hc)

abbrev FixedMasks (S : Finset B) := {T : Finset B // T.card=S.card}

def fixedMask (S : Finset B) (σ : Equiv.Perm B) : FixedMasks S :=
  ⟨pullbackMask S σ,pullbackMask_card S σ⟩

/-- Every fixed-size mask has exactly the same number of preimages. -/
theorem fixed_mask_fiber_count (S : Finset B) (T : FixedMasks S) :
    Fintype.card {σ : Equiv.Perm B // fixedMask S σ=T}=maskFiberCount S := by
  let e : {σ : Equiv.Perm B // fixedMask S σ=T} ≃
      {σ : Equiv.Perm B // pullbackMask S σ=T.val} :=
    { toFun := fun σ => ⟨σ.val, congrArg (fun z : FixedMasks S => z.val) σ.property⟩
      invFun := fun σ => ⟨σ.val, by
        apply Subtype.ext
        exact σ.property⟩
      left_inv := fun σ => Subtype.ext rfl
      right_inv := fun σ => Subtype.ext rfl }
  exact (Fintype.card_congr e).trans (pullback_fiber_count S T.val T.property)

/-- The full product mask map uses exactly one full name permutation per
coordinate; its preimage of an arbitrary mask family is the dependent
product of the actual one-coordinate fibers. -/
def fixedMaskFamily {J : Type*} (S : J→Finset B) (σ : J→Equiv.Perm B) :
    ∀ j,FixedMasks (S j) := fun j=>fixedMask (S j) (σ j)

noncomputable def familyMaskFiberEquiv {J : Type*} (S : J→Finset B) (T : ∀ j,FixedMasks (S j)) :
    {σ : J→Equiv.Perm B // fixedMaskFamily S σ=T} ≃
      (∀ j,{σ : Equiv.Perm B // fixedMask (S j) σ=T j}) where
  toFun σ := fun j=>⟨σ.val j,congrFun σ.property j⟩
  invFun θ := ⟨fun j=>(θ j).val,funext (fun j=>(θ j).property)⟩
  left_inv σ := Subtype.ext rfl
  right_inv θ := by funext j; exact Subtype.ext rfl

theorem family_mask_fiber_count {J : Type*} [Fintype J] [DecidableEq J]
    (S : J→Finset B) (T : ∀ j,FixedMasks (S j)) :
    Fintype.card {σ : J→Equiv.Perm B // fixedMaskFamily S σ=T}=
      ∏ j,maskFiberCount (S j) := by
  classical
  rw [Fintype.card_congr (familyMaskFiberEquiv S T),Fintype.card_pi]
  exact Finset.prod_congr rfl (fun j _=>fixed_mask_fiber_count (S j) (T j))

/-- Exact count for any event over the uniform product masks, including
arbitrary dependence of the event on all coordinates. -/
theorem mask_family_event_count {J : Type*} [Fintype J] [DecidableEq J]
    (S : J→Finset B) (T : Finset (∀ j,FixedMasks (S j))) :
    ((Finset.univ : Finset (J→Equiv.Perm B)).filter
      (fun σ=>fixedMaskFamily S σ∈T)).card=T.card*(∏ j,maskFiberCount (S j)) := by
  classical
  rw [←Finset.sum_card_fiberwise_eq_card_filter Finset.univ T (fixedMaskFamily S)]
  apply Finset.sum_const_nat
  intro t ht
  rw [←Fintype.card_subtype (fun σ : J→Equiv.Perm B=>fixedMaskFamily S σ=t)]
  exact family_mask_fiber_count S t

end
end DoubleCritical.FiniteExposure
