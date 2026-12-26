module
public import WindowTexActualCausalMeasuredFrameSlotFoldMaterial
public import WindowTexActualMeasuredForkCertificateMaterial
public import WindowTexActualTreeTranslationMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Schedule TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Rebase the very relative trees carried by the attained causal
slot data, without choosing another child's tree from an existential
receipt. The actual child work dates are parent prefix plus child
prefix plus actual prePaid. The genuine closing and detector gap
remain obligations of the physical measured parent, not this pure
certificate arithmetic. -/
theorem texActualCausalMeasuredFrameForkMaterial
    {k g : Nat} {Report Reply : Type}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (s row epochStart C beginAt opening closing : Nat) (failed : Bool)
    (data : Nat→TexActualCausalFrameSlotDatumMaterial Report Reply)
    (positive : 0<s)
    (relative : ∀ j<arity s,
      texActualTreeBegin (data j).tree=0 ∧
      texActualTreeStop (data j).tree=(data j).childPaid ∧
      ClockTree.TexActualExponentCertificate source epochStart C (s-decrement s)
        (row*arity s+j) (data j).tree) :
    let parentAt:=clockSum (fun j=>(data j).prePaid+2+(data j).postPaid)
    let childAt:=clockSum (fun j=>(data j).childPaid)
    let stopAt:=beginAt+opening+parentAt (arity s)+childAt (arity s)+closing
    opening+parentAt (arity s)+closing≤C*(2^s+if failed then arity s*2^s else 0) →
    (failed=true→TexOriginalPhysicalNodeGap source epochStart s row) →
    let kids:=fun j : Fin (arity s)=>texActualTreeShift
      (beginAt+opening+parentAt j.val+childAt j.val+(data j.val).prePaid) (data j.val).tree
    let tree:=ClockTree.fork beginAt stopAt (2^s) (arity s) failed kids
    (∀ j : Fin (arity s),texActualTreeBegin (kids j)=beginAt+opening+parentAt j.val+childAt j.val+(data j.val).prePaid) ∧
    (∀ j : Fin (arity s),texActualTreeStop (kids j)=beginAt+opening+parentAt j.val+childAt j.val+(data j.val).prePaid+(data j.val).childPaid) ∧
    texActualTreeBegin tree=beginAt ∧ texActualTreeStop tree=stopAt ∧
    ClockTree.TexActualExponentCertificate source epochStart C s row tree := by
  intro parentAt childAt stopAt parentBound gap kids tree
  have beginChild (j : Fin (arity s)) :
      texActualTreeBegin (kids j)=beginAt+opening+parentAt j.val+childAt j.val+(data j.val).prePaid := by
    change texActualTreeBegin (texActualTreeShift
      (beginAt+opening+parentAt j.val+childAt j.val+(data j.val).prePaid) (data j.val).tree)=_
    rw [texActualTreeShiftBegin,(relative j.val j.isLt).1,Nat.add_zero]
  have stopChild (j : Fin (arity s)) :
      texActualTreeStop (kids j)=beginAt+opening+parentAt j.val+childAt j.val+(data j.val).prePaid+(data j.val).childPaid := by
    change texActualTreeStop (texActualTreeShift
      (beginAt+opening+parentAt j.val+childAt j.val+(data j.val).prePaid) (data j.val).tree)=_
    rw [texActualTreeShiftStop,(relative j.val j.isLt).2.1]
  have certs (j : Fin (arity s)) : ClockTree.TexActualExponentCertificate source epochStart C
      (s-decrement s) (row*arity s+j.val) (kids j) :=
    texActualTreeShiftCertificate _ (relative j.val j.isLt).2.2
  have childStep : ∀ j,j<arity s→childAt (j+1)=childAt j+(data j).childPaid := by
    intro j _hj
    rfl
  exact ⟨beginChild,stopChild,rfl,rfl,
    texActualMeasuredForkCertificate source s row epochStart C beginAt stopAt opening closing failed
      parentAt childAt (fun j=>(data j).prePaid) (fun j=>(data j).childPaid) rfl childStep kids positive
      beginChild stopChild certs rfl parentBound gap⟩

end TwoTapes.Physical.Preparation
