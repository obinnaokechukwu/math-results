module
public import WindowTexOriginalActualShiftRetainedCuePaid
public import WindowTexOriginalActualRetireSavedAndFlag
public import WindowTexActualR6MovingPostFlagTablesMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact first eight states of the successful moving continuation:
one true cue-author row followed by the measured saved-left retire
and emitted flag bank. The original raw cue and saved coordinates
are the only B edits. -/
theorem texActualMovingSuccessCueRetireMeasuredMaterial {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 (2*a) (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m : Nat) (mp : 0<m) (atB : c.headB=W+Int.ofNat (6*m))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ownsA c.headA∧writesA c.headA)
    (leaseB : ∀ i≤m+1,ownsB (c.headB+Int.ofNat i))
    (cueGrant : writesB c.headB) (savedGrant : writesB (W+Int.ofNat (7*m+1))) :
    let cue:=texOriginalActualShiftRetainedCueRows (a:=2*a) D hg lane true
    let flag:=texOriginalActualRetireSavedAndFlagTable (a:=a) hg true
    let T:=phaseSpliceTable cue flag (1:Fin 2) (0:Fin 6)
    let seed:=phaseSpliceOldCfg 6 c
    let paid:=1+(m+4)
    let y:=run T seed paid
    let S:=W+Int.ofNat (7*m+1)
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=7 ∧
    y.headA=c.headA ∧ y.headB=S ∧
    stationarySlotPayload (by decide : 0<2) (y.tapeA c.headA)=(0:Fin 2) ∧
    texEpochRecordLeftRead hg (y.tapeB S)=false ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,z≠c.headA → y.tapeA z=c.tapeA z) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,z≠c.headB → z≠S → y.tapeB z=c.tapeB z) ∧
    (∀ z,texEpochLaneGuideRead D hg (y.tapeB z) lane.castSucc=
      if z=c.headB then true else texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc) := by
  intro cue flag T seed paid y S
  have ownB:ownsB c.headB:=by
    have h:=leaseB 0 (Nat.zero_le _)
    change ownsB (c.headB+0) at h
    rw [Int.add_zero] at h
    exact h
  obtain ⟨cm,ca,cb,cA,cMark,cOff,_cOther,cLeft,cRaw,cVisits,_⟩:=
    texOriginalActualShiftRetainedCuePaid D hg lane true c entry ownsA ownsB writesB grantA.1 ownB cueGrant
  let cOut:=run cue c 1
  have cueMode:cOut.state=1:=cm
  have earlyCue:∀ t<1,(run cue c t).state≠cOut.state:=by
    intro t ht
    have eq:t=0:=by omega
    subst t
    change c.state≠cOut.state
    rw [cueMode,entry] ; decide
  have cmRun:TexOriginalMeasuredWriteBank cue c 1 cOut ownsA ownsB:=⟨earlyCue,rfl,cVisits⟩
  let x:=phaseSpliceView (0:Fin 2) cOut
  have xA:x.headA=c.headA:=ca
  have xB:x.headB=c.headB:=cb
  have savedNow(i:Nat)(hi:i≤m+1):texEpochRecordLeftRead hg (x.tapeB (x.headB+Int.ofNat i))=decide (i=m+1):=by
    rw [xB]
    exact (cLeft _).trans (savedLeft i hi)
  obtain ⟨measF,fMode,fA,fB,fClear,fFlag,fOld,fOff,fOffB,fGuide,fRaw⟩:=
    texOriginalActualRetireSavedAndFlag D hg true x rfl c.headA W m mp xA (xB.trans atB) savedNow
      ownsA ownsB writesA writesB grantA (fun i hi=>by rw [xB]; exact leaseB i hi) savedGrant
  let fOut:=run flag (phaseSpliceView (0:Fin 6) cOut) (m+4)
  have fRun:TexOriginalMeasuredWriteBank flag (phaseSpliceView (0:Fin 6) cOut) (m+4) fOut ownsA ownsB:=measF
  have joined:=texOriginalMeasuredWriteBankAppend cue flag c cOut (0:Fin 6) fOut 1 (m+4) (by omega) ownsA ownsB cmRun fRun
  rw [cueMode] at joined
  have pose:y=phaseSpliceNewCfg 2 fOut:=joined.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]; exact joined
  · rw [pose]; exact congrArg (phaseSpliceNewMode 2) fMode
  · rw [pose]; exact fA
  · rw [pose]; exact fB
  · rw [pose]; exact fFlag
  · rw [pose]; exact fClear
  · intro z
    rw [pose]
    exact (fOld z).trans (congrArg (stationarySlotOld (by decide : 0<2)) (congrFun cA z))
  · intro z ne
    rw [pose]
    exact (fOff z ne).trans (congrFun cA z)
  · intro z
    rw [pose]
    exact (fRaw z).trans (cRaw z)
  · intro z nc ns
    rw [pose]
    exact (fOffB z ns).trans (cOff z nc)
  · intro z
    rw [pose]
    change texEpochLaneGuideRead D hg (fOut.tapeB z) lane.castSucc=_
    have h : texEpochLaneGuideRead D hg (fOut.tapeB z) lane.castSucc=texEpochLaneGuideRead D hg (cOut.tapeB z) lane.castSucc:=fGuide z lane.castSucc
    rw [h]
    by_cases eq:z=c.headB
    · rw [eq,ite_eq_left rfl]
      exact cMark
    · rw [ite_eq_right eq,show cOut.tapeB z=c.tapeB z from cOff z eq]

end TwoTapes.Physical.Preparation
