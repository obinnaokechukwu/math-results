module
public import WindowTexActualR6LateCodeThreePositiveMountedPaidMaterial
public import WindowTexActualR6LateCodeThreeWriterMountedPaidMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualR6LateCodeThreePrepareChoiceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actually reached positive readback record, not a supplied
future physical state, becomes the source of the genuine all-lane
stationary writer. Exact same selected S chronology and paid visits. -/
theorem texActualR6LateCodeThreePositiveReadbackWriterMaterial {q Q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration 17 a b) (paid writerPaid:Nat)
    (early:∀ t<paid,(run C.positive c t).state≠16)
    (hit:(run C.positive c paid).state=16)
    (ownsA ownsB:Int→Prop)
    (visits:∀ t≤paid,ownsA (run C.positive c t).headA ∧ ownsB (run C.positive c t).headB) :
    let p:=run C.positive c paid
    let actualLocal:=phaseSpliceView (5:Fin 6) p
    let w:=texOriginalFailedDirectSerialCfg (⟨0,hk⟩:Fin W.lanes) (texOriginalDirectSuffixSourceCfg actualLocal)
    (∀ t<writerPaid,(run C.writer w t).state≠Fin.last (11*W.lanes)) →
    (run C.writer w writerPaid).state=Fin.last (11*W.lanes) →
    (∀ t≤writerPaid,ownsA (run C.writer w t).headA ∧ ownsB (run C.writer w t).headB) →
    let readOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 18
      (texActualR6LateCodeThreePositiveRoomMaterial W) (texActualR6LateCodeThreePositiveExitMaterial q W hk) i)
    let writerOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 50
      (texActualR6LateCodeThreeWriterRoomMaterial W) (texActualR6LateCodeThreeWriterExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial readOut c
    let y:=run S seed (paid+writerPaid)
    y=texActualMovingRetagCfgMaterial writerOut (run C.writer w writerPaid) ∧
    y.state=lift (texActualR6FailedSuffixLateBranchModeMaterial q W) ∧
    (∀ t<paid+writerPaid,(run S seed t).state≠zero) ∧
    ∀ t≤paid+writerPaid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB := by
  intro p actualLocal w writerEarly writerHit writerVisits readOut writerOut seed y
  obtain ⟨readReplay,readQuiet,readMode,readVisits⟩:=texActualR6LateCodeThreePositiveMountedPaidMaterial W hk C
    rest lift S zero nonzero covered c paid early hit ownsA ownsB visits
  obtain ⟨writeReplay,writeQuiet,writeMode,writeVisits⟩:=texActualR6LateCodeThreeWriterMountedPaidMaterial W hk C
    rest lift S zero nonzero covered w writerPaid writerEarly writerHit ownsA ownsB writerVisits
  let writeSeed:=texActualMovingRetagCfgMaterial writerOut w
  have writeState:w.state=texOriginalFailedDirectLaneImage (⟨0,hk⟩:Fin W.lanes) (5:Fin 11) := rfl
  have notLast:w.state≠Fin.last (11*W.lanes) := by
    rw [writeState]
    intro h
    have hv:=congrArg Fin.val h
    unfold texOriginalFailedDirectLaneImage at hv
    rw [ite_eq_right (by decide:(5:Fin 11).val≠10)] at hv
    change 5=11*W.lanes at hv
    omega
  have outMode:writerOut w.state=lift (texActualR6LateCodeThreeWriterStartMaterial q W hk) := by
    unfold writerOut texActualR6MovingRangeSubRetagMaterial texActualR6LateCodeThreeWriterExitMaterial
    rw [ite_eq_right notLast,writeState]
    rfl
  have seam:run S seed paid=writeSeed := by
    have readEq:run S seed paid=texActualMovingRetagCfgMaterial readOut p := readReplay paid le_rfl
    have state:readOut p.state=writerOut w.state := by
      rw [←outMode] at readMode
      exact (congrArg Configuration.state readEq).symm.trans readMode
    rw [readEq]
    unfold writeSeed texActualMovingRetagCfgMaterial
    change (⟨readOut p.state,p.tapeA,p.tapeB,p.headA,p.headB⟩:Configuration Q a b)=
      ⟨writerOut w.state,p.tapeA,p.tapeB,p.headA,p.headB⟩
    rw [state]
  have endEq:y=run S writeSeed writerPaid := by
    change run S seed (paid+writerPaid)=_
    rw [texActualMovingRunAddMaterial,seam]
  refine ⟨endEq.trans (writeReplay writerPaid le_rfl),?_,?_,?_⟩
  · rw [endEq]
    exact writeMode
  · intro t cap
    by_cases first:t<paid
    · exact readQuiet t first
    · let u:=t-paid
      have tu:paid+u=t := by dsimp [u]; omega
      have bound:u<writerPaid := by dsimp [u]; omega
      rw [←tu,texActualMovingRunAddMaterial,seam]
      exact writeQuiet u bound
  · intro t cap
    by_cases first:t≤paid
    · exact readVisits t first
    · let u:=t-paid
      have tu:paid+u=t := by dsimp [u]; omega
      have bound:u≤writerPaid := by dsimp [u]; omega
      rw [←tu,texActualMovingRunAddMaterial,seam]
      exact writeVisits u bound

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The four measured code3 pieces form one genuine same-table
physical chronology. The next readback seed uses the actual attained
prepare/choice endpoint and the actual writer seed uses the attained
readback, with no additional launch tick or hypothetical endpoint. -/
theorem texActualR6LateCodeThreePositiveCompleteMaterial {q Q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b) (low:Fin b→Bool)
    (choiceRows:C.choose=texOriginalLateDirectZeroChoice low)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration 15 a b) (prepPaid readPaid writerPaid:Nat)
    (early:∀ t<prepPaid,(run C.prepared c t).state≠14)
    (hit:(run C.prepared c prepPaid).state=14)
    (B0 Bc:Int) (m e:Nat) (scale:m=2^e) (pos:0<m) (branch:e≠0)
    (atHigh:(run C.prepared c prepPaid).headB=Bc-2) (sameB:(run C.prepared c prepPaid).tapeB=c.tapeB)
    (align:B0+Int.ofNat (m-1)=Bc-2)
    (chart:∀ i<m,low (c.tapeB (B0+Int.ofNat i))=decide (i=0))
    (ownsA ownsB:Int→Prop)
    (prepVisits:∀ t≤prepPaid,ownsA (run C.prepared c t).headA ∧ ownsB (run C.prepared c t).headB) :
    let p:=run C.prepared c prepPaid
    let r:Configuration 17 a b:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 (phaseSpliceView (0:Fin 2) p))))
    let x:=run C.positive r readPaid
    let localWriter:=phaseSpliceView (5:Fin 6) x
    let w:=texOriginalFailedDirectSerialCfg (⟨0,hk⟩:Fin W.lanes) (texOriginalDirectSuffixSourceCfg localWriter)
    (∀ t<readPaid,(run C.positive r t).state≠16) →
    x.state=16 →
    (∀ t≤readPaid,ownsA (run C.positive r t).headA ∧ ownsB (run C.positive r t).headB) →
    (∀ t<writerPaid,(run C.writer w t).state≠Fin.last (11*W.lanes)) →
    (run C.writer w writerPaid).state=Fin.last (11*W.lanes) →
    (∀ t≤writerPaid,ownsA (run C.writer w t).headA ∧ ownsB (run C.writer w t).headB) →
    let prepOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 0
      (texActualR6LateCodeThreePrepareRoomMaterial W) (texActualR6LateCodeThreePrepareExitMaterial q W) i)
    let writerOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 50
      (texActualR6LateCodeThreeWriterRoomMaterial W) (texActualR6LateCodeThreeWriterExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial prepOut c
    let bill:=prepPaid+1+(readPaid+writerPaid)
    let y:=run S seed bill
    y=texActualMovingRetagCfgMaterial writerOut (run C.writer w writerPaid) ∧
    y.state=lift (texActualR6FailedSuffixLateBranchModeMaterial q W) ∧
    (∀ t<bill,(run S seed t).state≠zero) ∧
    ∀ t≤bill,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB := by
  intro p r x localWriter w readEarly readHit readVisits writeEarly writeHit writeVisits prepOut writerOut seed bill y
  obtain ⟨chosen,ta,tb,ha,hb,firstQuiet,firstVisits⟩:=
    texActualR6LateCodeThreePrepareChoiceMaterial W hk C low choiceRows rest lift S zero nonzero covered
      c prepPaid early hit B0 Bc m e scale pos atHigh sameB align chart ownsA ownsB prepVisits
  let readOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 18
    (texActualR6LateCodeThreePositiveRoomMaterial W) (texActualR6LateCodeThreePositiveExitMaterial q W hk) i)
  let readSeed:=texActualMovingRetagCfgMaterial readOut r
  have entry:r.state=0 := rfl
  have state:readSeed.state=lift (texActualR6MovingRangeSubModeMaterial q W 1 18
      (texActualR6LateCodeThreePositiveRoomMaterial W) (0:Fin 17)) := by
    change readOut r.state=_
    rw [entry]
    unfold readOut texActualR6MovingRangeSubRetagMaterial texActualR6LateCodeThreePositiveExitMaterial
    rw [ite_eq_right (by decide:(0:Fin 17)≠16)]
  have seam:run S seed (prepPaid+1)=readSeed := by
    rw [ite_eq_right branch] at chosen
    have sm: (run S seed (prepPaid+1)).state=readSeed.state := chosen.trans state.symm
    let z:=run S seed (prepPaid+1)
    change z=⟨readSeed.state,p.tapeA,p.tapeB,p.headA,p.headB⟩
    rw [←sm]
    change z=⟨z.state,p.tapeA,p.tapeB,p.headA,p.headB⟩
    rw [←ta,←tb,←ha,←hb]
  obtain ⟨finish,mode,secondQuiet,secondVisits⟩:=
    texActualR6LateCodeThreePositiveReadbackWriterMaterial W hk C rest lift S zero nonzero covered
      r readPaid writerPaid readEarly readHit ownsA ownsB readVisits writeEarly writeHit writeVisits
  have endEq:y=run S readSeed (readPaid+writerPaid) := by
    change run S seed (prepPaid+1+(readPaid+writerPaid))=_
    rw [texActualMovingRunAddMaterial,seam]
  refine ⟨endEq.trans finish,?_,?_,?_⟩
  · rw [endEq]
    exact mode
  · intro t cap
    by_cases before:t<prepPaid+1
    · exact firstQuiet t before
    · let u:=t-(prepPaid+1)
      have eq:prepPaid+1+u=t := by dsimp [u]; omega
      have bound:u<readPaid+writerPaid := by
        have h:t<prepPaid+1+(readPaid+writerPaid):=cap
        dsimp [u]
        omega
      rw [←eq,texActualMovingRunAddMaterial,seam]
      exact secondQuiet u bound
  · intro t cap
    by_cases before:t≤prepPaid+1
    · exact firstVisits t before
    · let u:=t-(prepPaid+1)
      have eq:prepPaid+1+u=t := by dsimp [u]; omega
      have bound:u≤readPaid+writerPaid := by
        have h:t≤prepPaid+1+(readPaid+writerPaid):=cap
        dsimp [u]
        omega
      rw [←eq,texActualMovingRunAddMaterial,seam]
      exact secondVisits u bound

end TwoTapes.Physical.Preparation
