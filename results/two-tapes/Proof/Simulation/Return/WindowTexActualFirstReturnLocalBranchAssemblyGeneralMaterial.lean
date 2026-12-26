module
public import WindowTexActualFirstReturnTokenBranchesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- General-tail literal same reached branch composition. The
positive physical child header rewind is present only in the
actual positive token branch, independent of the fixed tail
width. Both branch terminals are never falsely hit. Used for the
new measured cue-author tail as well as interim old local bank. -/
theorem texActualFirstReturnLocalBranchAssemblyGeneralMaterial {A B w : Nat}
    (token : Fin B→Bool) (stage : Table 6 A B) (rev : Table 4 A B) (tail : Table w A B) (tl : Fin w)
    (c : Configuration 3 A B) (entry : c.state=0)
    (stageSeed stageOut : Configuration 6 A B)
    (stageLaunch : stageSeed=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩)
    (stageStop : stageOut.state=phaseSpliceNewMode 4 (1:Fin 2))
    (tailOut : Configuration w A B)
    (e stagePaid tailPaid : Nat) (positiveTail : 0<tailPaid)
    (posToken : 0<e→token (c.tapeB c.headB)=true)
    (zeroToken : e=0→token (c.tapeB c.headB)=false)
    (ownsA ownsB : Int→Prop) (parkA : ownsA c.headA) (parkB : ownsB c.headB)
    (stageRun : TexOriginalMeasuredWriteBank stage stageSeed stagePaid stageOut ownsA ownsB)
    (zeroPose : e=0→stageOut.headB=c.headB)
    (stageHome : stageOut.headA=c.headA)
    (reverseRun : 0<e→
      TexOriginalMeasuredWriteBank rev (phaseSpliceView (phaseSpliceOldMode 2 (0:Fin 2)) stageOut)
        (1+e) ⟨phaseSpliceNewMode 2 (1:Fin 2),stageOut.tapeA,stageOut.tapeB,c.headA,c.headB⟩ ownsA ownsB)
    (tailRun : TexOriginalMeasuredWriteBank tail ⟨tl,stageOut.tapeA,stageOut.tapeB,c.headA,c.headB⟩ tailPaid tailOut ownsA ownsB) :
    let z:=phaseSpliceTable stage tail (phaseSpliceNewMode 4 (1:Fin 2)) tl
    let p:=phaseSpliceTable (phaseSpliceTable stage rev (phaseSpliceNewMode 4 (1:Fin 2)) (phaseSpliceOldMode 2 (0:Fin 2)))
      tail (phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))) tl
    let T:=texActualFirstReturnTokenBranchesTableMaterial token z p (⟨0,by omega⟩ : Fin (6+w)) (⟨0,by omega⟩ : Fin (6+4+w))
    let start:=phaseSpliceOldCfg (6+4+w) (phaseSpliceOldCfg (6+w) c)
    let paid:=stagePaid+(if e=0 then 0 else 1+e)+tailPaid
    let zeroOut:=phaseSpliceNewCfg 6 tailOut
    let positiveOut:=phaseSpliceNewCfg (6+4) tailOut
    let out:=if e=0 then phaseSpliceOldCfg (6+4+w) (phaseSpliceNewCfg 3 zeroOut)
      else phaseSpliceNewCfg (3+(6+w)) positiveOut
    TexOriginalMeasuredWriteBank T start (1+paid) out ownsA ownsB ∧
    (∀ t<1+paid,(run T start t).state≠phaseSpliceOldMode (6+4+w) (phaseSpliceNewMode 3 zeroOut.state) ∧
      (run T start t).state≠phaseSpliceNewMode (3+(6+w)) positiveOut.state) := by
  intro z p T start paid zeroOut positiveOut out
  have pp : 0<paid := by dsimp [paid]; omega
  have zBank (no : token (c.tapeB c.headB)=false) :
      TexOriginalMeasuredWriteBank z ⟨⟨0,by omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩ paid zeroOut ownsA ownsB := by
    have ez : e=0 := by
      by_contra nz
      have yes:=posToken (Nat.pos_of_ne_zero nz)
      rw [no] at yes
      cases yes
    have mid : phaseSpliceView tl stageOut=⟨tl,stageOut.tapeA,stageOut.tapeB,c.headA,c.headB⟩ := by
      change (⟨tl,stageOut.tapeA,stageOut.tapeB,stageOut.headA,stageOut.headB⟩ : Configuration w A B)=_
      rw [stageHome,zeroPose ez]
    have later : TexOriginalMeasuredWriteBank tail (phaseSpliceView tl stageOut) tailPaid tailOut ownsA ownsB := by
      rw [mid]
      exact tailRun
    have actual:=texOriginalMeasuredWriteBankAppend stage tail stageSeed stageOut tl tailOut stagePaid tailPaid positiveTail
      ownsA ownsB stageRun later
    rw [stageLaunch,stageStop] at actual
    have clock : paid=stagePaid+tailPaid := by simp only [paid,ez,ite_true,Nat.add_zero]
    rw [clock]
    exact actual
  have pBank (yes : token (c.tapeB c.headB)=true) :
      TexOriginalMeasuredWriteBank p ⟨⟨0,by omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩ paid positiveOut ownsA ownsB := by
    have nz : e≠0 := by
      intro ez
      have no:=zeroToken ez
      rw [yes] at no
      cases no
    let revOut : Configuration 4 A B:=⟨phaseSpliceNewMode 2 (1:Fin 2),stageOut.tapeA,stageOut.tapeB,c.headA,c.headB⟩
    let pre:=phaseSpliceTable stage rev stageOut.state (phaseSpliceOldMode 2 (0:Fin 2))
    let preOut:=phaseSpliceNewCfg 6 revOut
    have earlier:=texOriginalMeasuredWriteBankAppend stage rev stageSeed stageOut (phaseSpliceOldMode 2 0)
      revOut stagePaid (1+e) (by omega) ownsA ownsB stageRun (reverseRun (Nat.pos_of_ne_zero nz))
    have final :=texOriginalMeasuredWriteBankAppend pre tail (phaseSpliceOldCfg 4 stageSeed) preOut tl tailOut
      (stagePaid+(1+e)) tailPaid positiveTail ownsA ownsB earlier tailRun
    have preEq : pre=phaseSpliceTable stage rev (phaseSpliceNewMode 4 (1:Fin 2)) (phaseSpliceOldMode 2 (0:Fin 2)) := by
      unfold pre
      rw [stageStop]
    have preMode : preOut.state=phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2)) := rfl
    rw [stageLaunch,preEq,preMode] at final
    have clock : paid=stagePaid+(1+e)+tailPaid := by simp only [paid,ite_eq_right nz]
    rw [clock]
    exact final
  have combined:=texActualFirstReturnTokenBranchesMeasuredMaterial token z p (⟨0,by omega⟩ : Fin (6+w)) (⟨0,by omega⟩ : Fin (6+4+w)) c entry paid pp zeroOut positiveOut
    ownsA ownsB parkA parkB zBank pBank
  refine ⟨?_,combined.2⟩
  by_cases ez : e=0
  · have no:=zeroToken ez
    have actual:=combined.1
    simp only [no,Bool.false_eq_true,ite_false] at actual
    have outEq : out=phaseSpliceOldCfg (6+4+w) (phaseSpliceNewCfg 3 zeroOut) := by dsimp [out]; rw [ite_eq_left ez]
    rw [outEq]
    exact actual
  · have yes:=posToken (Nat.pos_of_ne_zero ez)
    have actual:=combined.1
    simp only [ite_eq_left yes] at actual
    have outEq : out=phaseSpliceNewCfg (3+(6+w)) positiveOut := by dsimp [out]; rw [ite_eq_right ez]
    rw [outEq]
    exact actual

end TwoTapes.Physical.Preparation
