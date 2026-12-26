module
public import SharpSparseBases.AlgorithmLocalFinite
import Mathlib.Tactic

/-! Fixing an actual supported coordinate is a singleton conditional
support. The exact fibre equivalence identifies all other draws. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
universe u v
variable {I : Type u} {α : I→Type v} [Fintype I] [DecidableEq I]
  [∀ i,DecidableEq (α i)]

def fixSupport (F : ∀ i,Finset (α i)) (i : I) (a : {a // a∈F i}) :
    ∀ j,Finset (α j) :=
  fun j=>if h : j=i then {h.symm ▸ a.val} else F j

def fixedBase (F : ∀ i,Finset (α i)) (i : I) (a : {a // a∈F i})
    (base : SupportAssignment F) : SupportAssignment (fixSupport F i a) :=
  fun j=>
    if h : j=i then ⟨h.symm ▸ a.val,by simp [fixSupport,h]⟩
    else ⟨(base j).val,by simp [fixSupport,h]⟩

def unfix (F : ∀ i,Finset (α i)) (i : I) (a : {a // a∈F i})
    (p : SupportAssignment (fixSupport F i a)) : SupportAssignment F :=
  fun j=>⟨(p j).val,by
    by_cases h : j=i
    · subst j
      have he : (p i).val=a.val := by simpa [fixSupport] using (p i).property
      exact he.symm ▸ a.property
    · simpa [fixSupport,h] using (p j).property⟩

omit [Fintype I] [∀ i,DecidableEq (α i)] in
theorem unfix_at (F : ∀ i,Finset (α i)) (i : I) (a : {a // a∈F i})
    (p : SupportAssignment (fixSupport F i a)) : unfix F i a p i=a := by
  apply Subtype.ext
  simpa [unfix,fixSupport] using (p i).property

def fixFibreEquiv (F : ∀ i,Finset (α i)) (i : I) (a : {a // a∈F i}) :
    SupportAssignment (fixSupport F i a) ≃ {p : SupportAssignment F // p i=a} where
  toFun p := ⟨unfix F i a p,unfix_at F i a p⟩
  invFun p j := ⟨(p.val j).val,by
    by_cases h : j=i
    · subst j
      simp [fixSupport,p.property]
    · simp [fixSupport,h]⟩
  left_inv p := by funext j; apply Subtype.ext; rfl
  right_inv p := by apply Subtype.ext; funext j; apply Subtype.ext; rfl

end SharpSparseBases.Algorithm
