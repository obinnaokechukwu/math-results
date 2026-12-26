module
public import WindowTexOriginalActualShiftRetainedCuePaid
public import WindowTexOriginalActualShiftFindsActiveStageInlet
public import WindowTexOriginalRetainedRightGuideMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual first four moving readiness states: from W+m find the
real W-high via the original identical read-only right-seek table,
then pay the literal selected cue-author row. No A short required. -/
theorem texActualInitialMovingReadyWallCueMaterial {a b k r:Nat}
    (D:(Fin (k+1)→Bool)≃Fin r) (hg:0<r) (lane:Fin k)
    (c:Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry:c.state=0)
    (W:Int) (m:Nat)
    (atB:c.headB=W+Int.ofNat m)
    (chart:∀ z,c.headB≤z → z≤W+Int.ofNat (6*m) →
      texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (ownsA ownsB writesB:Int→Prop) (park:ownsA c.headA)
    (lease:∀ z,c.headB≤z → z≤W+Int.ofNat (6*m) → ownsB z)
    (grant:writesB (W+Int.ofNat (6*m))) :
    let H:=W+Int.ofNat (6*m)
    let wall:=texOriginalActualShiftChildRightSeek (a:=a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    let cue:=texOriginalActualShiftRetainedCueRows (a:=a) D hg lane true
    let T:=phaseSpliceTable wall cue (1:Fin 2) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 c
    let paid:=5*m+1+1
    let y:=run T seed paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB∧y.state=3∧y.headA=c.headA∧y.headB=H∧y.tapeA=c.tapeA∧
    texEpochLaneGuideRead D hg (y.tapeB H) lane.castSucc=true ∧
    (∀ z,z≠H → y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc → texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) := by
  intro H wall cue T seed paid y
  have le:c.headB≤H:=by rw [atB]; exact Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) W
  have cast:Int.ofNat (6*m)=Int.ofNat m+Int.ofNat (5*m):=by
    exact (congrArg Int.ofNat (show 6*m=m+5*m by omega)).trans (Int.ofNat_add_ofNat m (5*m)).symm
  have dist:H-c.headB=Int.ofNat (5*m):=by
    change W+Int.ofNat (6*m)-c.headB=_
    rw [atB,cast]
    omega
  have clock:((H-c.headB).toNat+1)=5*m+1:=by rw [dist]; rfl
  have found:=texOriginalRetainedActualParentRight (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)) c entry H le chart ownsA ownsB park lease
  have wallRun:ReadOnlyBankRun wall c (5*m+1) 1 c.headA H ownsA ownsB:=by
    rw [clock] at found
    exact found
  let mid:=run wall c (5*m+1)
  have poseMid:mid=⟨1,c.tapeA,c.tapeB,c.headA,H⟩:=wallRun.2.1
  let next:=phaseSpliceView (0:Fin 2) mid
  have nA:next.headA=c.headA:=by
    change mid.headA=c.headA
    rw [poseMid]
  have nB:next.headB=H:=by
    change mid.headB=H
    exact congrArg Configuration.headB poseMid
  have nTapeA:next.tapeA=c.tapeA:=by
    change mid.tapeA=c.tapeA
    rw [poseMid]
  have nTapeB:next.tapeB=c.tapeB:=by
    change mid.tapeB=c.tapeB
    rw [poseMid]
  have nOwnA:ownsA next.headA:= (wallRun.2.2 _ le_rfl).1
  have nOwnB:ownsB next.headB:= (wallRun.2.2 _ le_rfl).2
  obtain ⟨mode,a,b,ta,mark,off,other,left,raw,visits,_⟩:=texOriginalActualShiftRetainedCuePaid D hg lane true next rfl ownsA ownsB writesB
    nOwnA nOwnB (nB.symm ▸ grant)
  let out:=run cue next 1
  have midMeasured:TexOriginalMeasuredWriteBank wall c (5*m+1) mid ownsA ownsB:=by
    refine ⟨?_,rfl,wallRun.2.2⟩
    intro t ht
    have stop:mid.state=1:=congrArg Configuration.state poseMid
    rw [stop]
    exact wallRun.1 t ht
  have outMeasured:TexOriginalMeasuredWriteBank cue next 1 out ownsA ownsB:=by
    refine ⟨?_,rfl,visits⟩
    intro t ht
    have zero:t=0:=by omega
    subst t
    change (0:Fin 2)≠out.state
    rw [mode]
    decide
  have join:=texOriginalMeasuredWriteBankAppend wall cue c mid (0:Fin 2) out (5*m+1) 1 (by decide) ownsA ownsB midMeasured outMeasured
  have stop:mid.state=1:=congrArg Configuration.state poseMid
  rw [stop] at join
  have pose:y=phaseSpliceNewCfg 2 out:=join.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]; exact join
  · rw [pose]; exact congrArg (phaseSpliceNewMode 2) mode
  · rw [pose]; exact a.trans nA
  · rw [pose]; exact b.trans nB
  · rw [pose]; exact ta.trans nTapeA
  · rw [pose]
    change texEpochLaneGuideRead D hg (out.tapeB H) lane.castSucc=true
    rw [←nB]
    exact mark
  · intro z ne
    rw [pose]
    exact (off z (fun h=>ne (h.trans nB))).trans (congrFun nTapeB z)
  · intro z j ne
    rw [pose]
    exact (other z j ne).trans (congrArg (fun w=>texEpochLaneGuideRead D hg w j) (congrFun nTapeB z))
  · intro z
    rw [pose]
    exact (left z).trans (congrArg (texEpochRecordLeftRead hg) (congrFun nTapeB z))
  · intro z
    rw [pose]
    exact (raw z).trans (congrArg (stationarySlotOld (texEpochRecordGuidePos hg)) (congrFun nTapeB z))

end TwoTapes.Physical.Preparation
