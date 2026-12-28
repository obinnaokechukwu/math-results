module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fintype

/-! # Full-product restriction to the positions of interest.
Restriction of a full Cartesian function sample along any finite embedding
has constant fibre. Unlike a permutation restriction, its unobserved
coordinates are arbitrary independent functions on the complement. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
noncomputable section
local instance coverageRestrictionPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {I X Ω : Type*} [Fintype I] [Fintype X] [Fintype Ω]
variable (f : I ↪ X)

def restrictFunction (g : X→Ω) : I→Ω := fun i=>g (f i)

noncomputable def extensionFunction (y : I→Ω) (z : {x : X // x∉Set.range f}→Ω) : X→Ω := by
  classical
  exact fun x=>if hx : x∈Set.range f then y (Classical.choose hx) else z ⟨x,hx⟩

omit [Fintype X] [Fintype Ω] in
theorem extension_function_on (y : I→Ω) (z : {x : X // x∉Set.range f}→Ω) (i : I) :
    extensionFunction f y z (f i)=y i := by
  classical
  have hi : f i∈Set.range f:=⟨i,rfl⟩
  rw [extensionFunction,dite_eq_left hi]
  exact congrArg y (f.injective (Classical.choose_spec hi))

omit [Fintype X] [Fintype Ω] in
theorem extension_function_off (y : I→Ω) (z : {x : X // x∉Set.range f}→Ω)
    (x : {x : X // x∉Set.range f}) : extensionFunction f y z x.val=z x := by
  classical
  rw [extensionFunction,dite_eq_right x.property]

/-- Exact constant-size inverse image over any prescribed restriction. -/
noncomputable def restrictionFiberEquiv (y : I→Ω) :
    {g : X→Ω // restrictFunction f g=y} ≃ ({x : X // x∉Set.range f}→Ω) where
  toFun g:=fun x=>g.val x.val
  invFun z:=⟨extensionFunction f y z, by
    funext i
    change extensionFunction f y z (f i)=y i
    exact extension_function_on f y z i⟩
  left_inv g:=by
    classical
    apply Subtype.ext
    funext x
    by_cases hx:x∈Set.range f
    · obtain ⟨i,rfl⟩:=hx
      change extensionFunction f y (fun x=>g.val x.val) (f i)=g.val (f i)
      calc
        _ = y i := extension_function_on f y (fun x=>g.val x.val) i
        _ = _ := by
          have hi := congrFun g.property i
          change g.val (f i)=y i at hi
          exact hi.symm
    · exact extension_function_off f y (fun x=>g.val x.val) ⟨x,hx⟩
  right_inv z:=by funext x; exact extension_function_off f y z x

noncomputable def restrictionMultiplicity : ℕ :=
  Fintype.card ({x : X // x∉Set.range f}→Ω)

theorem restrict_function_fiber_count (y : I→Ω) :
    Fintype.card {g : X→Ω // restrictFunction f g=y}=restrictionMultiplicity (Ω:=Ω) f :=
    Fintype.card_congr (restrictionFiberEquiv f y)

noncomputable def restrictionEvent (T : Finset (I→Ω)) : Finset (X→Ω) := by
  classical
  exact Finset.univ.filter (fun g=>restrictFunction f g∈T)

theorem restriction_event_card (T : Finset (I→Ω)) :
    (restrictionEvent f T).card=T.card*restrictionMultiplicity (Ω:=Ω) f := by
  classical
  rw [restrictionEvent,←Finset.sum_card_fiberwise_eq_card_filter Finset.univ T (restrictFunction f)]
  apply Finset.sum_const_nat
  intro g hg
  rw [←Fintype.card_subtype (fun z : X→Ω=>restrictFunction f z=g)]
  exact restrict_function_fiber_count f g

theorem restriction_total_card :
    Fintype.card (X→Ω)=Fintype.card (I→Ω)*restrictionMultiplicity (Ω:=Ω) f := by
  classical
  simpa [restrictionEvent] using restriction_event_card f (Finset.univ : Finset (I→Ω))

end
end DoubleCritical.FiniteExposure
