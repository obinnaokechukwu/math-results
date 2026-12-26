module
public import WindowTexOriginalHierarchyBinaryCounterArithmeticMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The exact low ones and first terminating cell of the binary
counter are physical digits to traverse, including an empty
cell when carry extends the finite word. -/
theorem texHierarchyBinaryLowOnesReadMaterial (word : List Bool):
    (∀ i<texHierarchyBinaryLowOnesMaterial word,word[i]?=some true) ∧
    word[texHierarchyBinaryLowOnesMaterial word]?≠some true :=by
  induction word with
  | nil=>simp [texHierarchyBinaryLowOnesMaterial]
  | cons b tail ih=>
    cases b with
    | false=>simp [texHierarchyBinaryLowOnesMaterial]
    | true=>
      refine ⟨?_,?_⟩
      · intro i hi
        cases i with
        | zero=>rfl
        | succ i=>
          have inside : i<texHierarchyBinaryLowOnesMaterial tail:=by
            simp only [texHierarchyBinaryLowOnesMaterial] at hi
            omega
          exact ih.1 i inside
      · simpa only [texHierarchyBinaryLowOnesMaterial,List.getElem?_cons_succ] using ih.2

/-- The physical carry's exact cell update is the logical binary
increment on every nonnegative cell, including all blank cells
beyond the incremented word. -/
theorem texHierarchyBinaryIncrementReadMaterial (word : List Bool) (i : Nat):
    (texHierarchyBinaryIncrementMaterial word)[i]?=
      if i<texHierarchyBinaryLowOnesMaterial word then some false else
      if i=texHierarchyBinaryLowOnesMaterial word then some true else word[i]? :=by
  induction word generalizing i with
  | nil=>
    cases i with
    | zero=>rfl
    | succ i=>simp [texHierarchyBinaryIncrementMaterial,texHierarchyBinaryLowOnesMaterial]
  | cons b tail ih=>
    cases b with
    | false=>
      cases i with
      | zero=>rfl
      | succ i=>simp [texHierarchyBinaryIncrementMaterial,texHierarchyBinaryLowOnesMaterial]
    | true=>
      cases i with
      | zero=>simp [texHierarchyBinaryIncrementMaterial,texHierarchyBinaryLowOnesMaterial]
      | succ i=>
        simp only [texHierarchyBinaryIncrementMaterial,texHierarchyBinaryLowOnesMaterial,List.getElem?_cons_succ]
        have sameLt : i+1<texHierarchyBinaryLowOnesMaterial tail+1↔i<texHierarchyBinaryLowOnesMaterial tail:=by omega
        have sameEq : i+1=texHierarchyBinaryLowOnesMaterial tail+1↔i=texHierarchyBinaryLowOnesMaterial tail:=by omega
        simpa only [sameLt,sameEq] using ih i

end TwoTapes.Physical.Preparation
