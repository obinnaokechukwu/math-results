module
public import Erdos1189.BinCodeRoster
public import Erdos1189.LocalCodeCongr

@[expose] public section
namespace Erdos1189
open scoped Classical

/-- Extend independent actual choices indexed by the ordered large bins
to all bins, preserving the supplied small codewords. This is just a
dependent transport along the actual large-bin injection. -/
noncomputable def extendLargeCode {I:Type*} {C:I → Type*} {b:ℕ}
    (large:Fin b ↪ I) (selected:∀ j,C (large j)) (base:∀ a,C a) (a:I) : C a :=
  if h:∃ j:Fin b,large j=a then
    cast (congrArg C (Classical.choose_spec h)) (selected (Classical.choose h))
  else base a

theorem extendLargeCode_large {I:Type*} {C:I → Type*} {b:ℕ}
    (large:Fin b ↪ I) (selected:∀ j,C (large j)) (base:∀ a,C a) (j:Fin b) :
    extendLargeCode large selected base (large j)=selected j := by
  unfold extendLargeCode
  have hh:∃ j':Fin b,large j'=large j:=⟨j,rfl⟩
  rw [dite_eq_left hh]
  have he:Classical.choose hh=j:=large.injective (Classical.choose_spec hh)
  have htransport (j' k:Fin b) (h:j'=k):
      cast (congrArg C (congrArg large h)) (selected j')=selected k := by
    subst k
    rfl
  exact htransport _ _ he

theorem extendLargeCode_small {I:Type*} {C:I → Type*} {b:ℕ}
    (large:Fin b ↪ I) (selected:∀ j,C (large j)) (base:∀ a,C a) (a:I)
    (h:∀ j:Fin b,large j≠a) :
    extendLargeCode large selected base a=base a := by
  unfold extendLargeCode
  rw [dite_eq_right (fun hh=>h (Classical.choose hh) (Classical.choose_spec hh))]

end Erdos1189
