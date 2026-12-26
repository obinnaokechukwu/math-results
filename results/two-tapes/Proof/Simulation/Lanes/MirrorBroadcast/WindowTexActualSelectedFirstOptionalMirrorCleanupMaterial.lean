module
public import WindowTexActualEpochMirrorHighDeposit
public import WindowTexActualEpochMeasuredBankAppend
public import WindowTexActualRetainedCapturesAndRewindsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact original R2 optional cleanup, installed on the
actual selected carrier. The last-lane bit is fixed by the
controller, not a runtime choice. Both branches pay one row. -/
def texActualSelectedFirstOptionalMirrorCleanupTableMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lastLane : Bool) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>if q=0 then
    ⟨1,x,if lastLane then texEpochMirrorHighStamp D hg y false else y,.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

/-- Actual one paid optional cleanup at the attained mirror
high. In the final-lane branch the original stamp clears
record-left and every guide there, and holds complete raw B.
In the other branch it echoes the entire word. No arbitrary
prior marker or extra motion is asserted. -/
theorem texActualSelectedFirstOptionalMirrorCleanupMeasuredMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lastLane : Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (ownsA ownsB writesB : Int→Prop) (parkA : ownsA c.headA) (parkB : ownsB c.headB)
    (_grant : lastLane=true → writesB c.headB) :
    let T:=texActualSelectedFirstOptionalMirrorCleanupTableMaterial D hg lastLane
    let x:=run T c 1
    TexEpochMeasuredBankCut T c 1 1 ownsA ownsB ∧
    x=⟨1,c.tapeA,if lastLane then overwrite c.tapeB c.headB
        (texEpochMirrorHighStamp D hg (c.tapeB c.headB) false) else c.tapeB,c.headA,c.headB⟩ ∧
    (∀ z,z≠c.headB → x.tapeB z=c.tapeB z) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (lastLane=true → texEpochRecordLeftRead hg (x.tapeB c.headB)=false ∧
      ∀ j,texEpochLaneGuideRead D hg (x.tapeB c.headB) j=false) ∧
    (lastLane=false → x.tapeB=c.tapeB) := by
  intro T x
  have echo {q : Nat} (w : Int→Fin q) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z
    · simp [overwrite,eq]
    · simp [overwrite,eq]
  have row : T 0 (c.tapeA c.headA) (c.tapeB c.headB)=
      ⟨1,c.tapeA c.headA,if lastLane then texEpochMirrorHighStamp D hg (c.tapeB c.headB) false else c.tapeB c.headB,.stay,.stay⟩ := rfl
  have finish : x=⟨1,c.tapeA,if lastLane then overwrite c.tapeB c.headB
      (texEpochMirrorHighStamp D hg (c.tapeB c.headB) false) else c.tapeB,c.headA,c.headB⟩ := by
    change step T c=_
    unfold step
    rw [entry,row]
    cases lastLane
    · simp [echo,Motion.delta]
    · simp [echo,Motion.delta]
  have measured : TexEpochMeasuredBankCut T c 1 1 ownsA ownsB := by
    refine ⟨?_,?_,?_⟩
    · intro t ht bad
      have eq : t=0 := by omega
      subst t
      exact (by decide : (0:Fin 2)≠1) (entry.symm.trans bad)
    · change x.state=1
      rw [finish]
    · intro t ht
      by_cases z : t=0
      · subst t
        exact ⟨parkA,parkB⟩
      · have eq : t=1 := by omega
        subst t
        change ownsA x.headA ∧ ownsB x.headB
        rw [finish]
        exact ⟨parkA,parkB⟩
  refine ⟨measured,finish,?_,?_,?_,?_⟩
  · intro z hz
    rw [finish]
    cases lastLane
    · rfl
    · simp [overwrite,hz]
  · intro z
    rw [finish]
    cases lastLane
    · rfl
    · by_cases eq : z=c.headB
      · subst z
        change stationarySlotOld (texEpochRecordGuidePos hg) (overwrite c.tapeB c.headB (texEpochMirrorHighStamp D hg (c.tapeB c.headB) false) c.headB)=_
        simp only [overwrite]
        exact (texEpochMirrorHighStampFields D hg (c.tapeB c.headB) false).2.2.2
      · simp [overwrite,eq]
  · intro yes
    rw [finish,yes]
    have actual := texEpochMirrorHighStampFields D hg (c.tapeB c.headB) false
    change texEpochRecordLeftRead hg (overwrite c.tapeB c.headB (texEpochMirrorHighStamp D hg (c.tapeB c.headB) false) c.headB)=false ∧
      ∀ j,texEpochLaneGuideRead D hg (overwrite c.tapeB c.headB (texEpochMirrorHighStamp D hg (c.tapeB c.headB) false) c.headB) j=false
    simp only [overwrite]
    exact ⟨actual.2.1,fun j=>(actual.2.2.1 j).trans (by simp)⟩
  · intro no
    rw [finish,no]
    rfl

end TwoTapes.Physical.Preparation
