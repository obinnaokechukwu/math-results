module
public import WindowTexActualR6LateCodeThreePositiveMountedPaidMaterial
public import WindowTexActualR6LateCodeThreeWriterMountedPaidMaterial
public import WindowTexActualLateProjectedRunJoinMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualR6LateCodeThreePrepareChoicePrefixFieldsMaterial
public import WindowTexActualLateCodeThreeSelectedPositivePrepareReadbackMaterial
public import WindowTexActualLateCodeThreeSelectedWriterMeasuredMaterial
public import WindowTexActualLateCodeThreePrepareRowCustodyMaterial
public import WindowTexActualLateCodeThreeReadbackRowCustodyMaterial
public import WindowTexActualLateCodeThreeWriterRowCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actually reached positive readback record, not a supplied
future physical state, becomes the source of the genuine all-lane
stationary writer. Exact same selected S chronology and paid visits. -/
theorem texActualR6LateCodeThreePositiveReadbackWriterPrefixFieldsMaterial {q Q a b:Nat} {α β : Type} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (Aobs : Fin a→α) (Bobs : Fin b→β)
    (readHeld : ∀ q x y,Aobs (C.positive q x y).writeA=Aobs x ∧ Bobs (C.positive q x y).writeB=Bobs y)
    (writerHeld : ∀ q x y,Aobs (C.writer q x y).writeA=Aobs x ∧ Bobs (C.writer q x y).writeB=Bobs y)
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
    (∀ t≤paid+writerPaid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    (∀ t≤paid+writerPaid,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (∀ z,Bobs ((run S seed t).tapeB z)=Bobs (seed.tapeB z))) := by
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
  refine ⟨endEq.trans (writeReplay writerPaid le_rfl),?_,?_,?_,?_⟩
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

  · have heldRead:=texActualLateProjectedMountedRunCustodyMaterial C.positive S readOut Aobs Bobs readHeld c seed paid rfl readReplay
    have heldWrite:=texActualLateProjectedMountedRunCustodyMaterial C.writer S writerOut Aobs Bobs writerHeld w writeSeed writerPaid rfl writeReplay
    exact texActualLateProjectedRunJoinMaterial S seed writeSeed paid writerPaid Aobs Bobs seam heldRead heldWrite

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The four measured code3 pieces form one genuine same-table
physical chronology. The next readback seed uses the actual attained
prepare/choice endpoint and the actual writer seed uses the attained
readback, with no additional launch tick or hypothetical endpoint. -/
theorem texActualR6LateCodeThreePositiveCompletePrefixFieldsMaterial {q Q a b:Nat} {α β : Type} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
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
    (Aobs : Fin a→α) (Bobs : Fin b→β)
    (prepHeld : ∀ q x y,Aobs (C.prepared q x y).writeA=Aobs x ∧ Bobs (C.prepared q x y).writeB=Bobs y)
    (readHeld : ∀ q x y,Aobs (C.positive q x y).writeA=Aobs x ∧ Bobs (C.positive q x y).writeB=Bobs y)
    (writerHeld : ∀ q x y,Aobs (C.writer q x y).writeA=Aobs x ∧ Bobs (C.writer q x y).writeB=Bobs y)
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
    (∀ t≤bill,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    (∀ t≤bill,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (∀ z,Bobs ((run S seed t).tapeB z)=Bobs (seed.tapeB z))) := by
  intro p r x localWriter w readEarly readHit readVisits writeEarly writeHit writeVisits prepOut writerOut seed bill y
  obtain ⟨chosen,ta,tb,ha,hb,firstQuiet,firstVisits,firstHeld⟩:=
    texActualR6LateCodeThreePrepareChoicePrefixFieldsMaterial W hk C low choiceRows rest lift S zero nonzero covered
      Aobs Bobs prepHeld c prepPaid early hit B0 Bc m e scale pos atHigh sameB align chart ownsA ownsB prepVisits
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
  obtain ⟨finish,mode,secondQuiet,secondVisits,secondHeld⟩:=
    texActualR6LateCodeThreePositiveReadbackWriterPrefixFieldsMaterial W hk C rest lift S zero nonzero covered
      Aobs Bobs readHeld writerHeld r readPaid writerPaid readEarly readHit ownsA ownsB readVisits writeEarly writeHit writeVisits
  have endEq:y=run S readSeed (readPaid+writerPaid) := by
    change run S seed (prepPaid+1+(readPaid+writerPaid))=_
    rw [texActualMovingRunAddMaterial,seam]
  refine ⟨endEq.trans finish,?_,?_,?_,?_⟩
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

  · exact texActualLateProjectedRunJoinMaterial S seed readSeed (prepPaid+1) (readPaid+writerPaid) Aobs Bobs seam firstHeld secondHeld

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Concrete selected four-piece code3 from true returned-slot
painted fields and actual B header/mark/leases. All local runs
are caused by the attained prior endpoint. Same fixed S complete
paid quiet chronology, literal writer output at Aj,D. -/
theorem texActualR6LateCodeThreeSelectedPositivePrefixFieldsMaterial {q Q p a b r g raw:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool)
    (c:Configuration 2 (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b)) (entry:c.state=0)
    (Bp Bc B0:Int) (K m s:Nat) (room:8≤K) (mp:0<m) (sp:0<s) (e:Nat) (ep:0<e)
    (scale:m=2^e) (atB:c.headB=Bc) (align:B0+Int.ofNat (m-1)=Bc-2)
    (wholeLo:∀ i<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c.tapeA (c.headA+Int.ofNat i))))=decide (i=0))
    (shortLo:∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA
       (c.tapeA (c.headA+Int.ofNat i)))=decide (i=0))
    (shortHi:∀ i<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
       (c.tapeA (c.headA+Int.ofNat i)))=decide (i+1=m))
    (wholeHi:∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c.tapeA (c.headA+Int.ofNat i))))=decide (i+1=K*m))
    (shortChart:∀ i<m,let w:=c.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m))
    (childHeader:∀ i<e,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc+Int.ofNat i))))=decide (i+1=e))
    (childChart:∀ i<e,(texChildHeaderPackedWriter hd).first (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc+Int.ofNat i))))=decide (i=0))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z)))))=decide (z=Bp))
    (parentChart:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ z,c.headA≤z → z≤c.headA+Int.ofNat (4*m) → ownsA z)
    (recordGrant:∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (cross:∀ i≤2,ownsB (Bc-2+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (recordLease:∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i))
    (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i))
    (lease:∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (park:ownsB c.headB) (back:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (L:Nat) (center:Fin W.lanes→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (marked:∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j).2=decide (i=center j))
    (writerHome:∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))))))=decide (i=0))
    (writerLease:∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary:∀ j i,i<4*m+1→grant (Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)))
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (S:Table Q (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b)) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) :
    let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    let _V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
    let prepSeed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    let prepPaid:=(K*m+K*m+2)+(4*m+2)
    let preparedOut:=run C.prepared prepSeed prepPaid
    let readBase:=phaseSpliceView (0:Fin 2) preparedOut
    let readSeed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 readBase)))
    let readPaid:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s))
    let y:=run C.positive readSeed readPaid
    let _datum:=fun i=>stationaryTaggedSlotData hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr
        (c.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))
    let writerBase:=phaseSpliceView (5:Fin 6) y
    let _writerSeed:=texOriginalFailedDirectSerialCfg (⟨0,hk⟩:Fin W.lanes) (texOriginalDirectSuffixSourceCfg writerBase)
    let n:=4*m+1
    let bill:=fun j:Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let writerPaid:=(List.ofFn bill).sum
    let prepOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 0
      (texActualR6LateCodeThreePrepareRoomMaterial W) (texActualR6LateCodeThreePrepareExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial prepOut prepSeed
    let total:=prepPaid+1+(readPaid+writerPaid)
    let _out:=run S seed total
    let _addr:=fun (j:Fin W.lanes) i=>Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)
    let _word:=fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    let Aobs:=fun w:Fin (TexActualSuccessShiftA p a)=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let Bobs:=fun w:Fin (r*TexOriginalSharedFrameB p b)=>
      (stationarySlotPayload gr w,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr w))
    ∀ t≤total,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (c.tapeA z)) ∧
      ∀ z,Bobs ((run S seed t).tapeB z)=Bobs (c.tapeB z) := by
  intro C V prepSeed prepPaid preparedOut readBase readSeed readPaid y datum writerBase writerSeed n bill writerPaid prepOut seed total out addr word Aobs Bobs
  obtain ⟨prepEarly,prepHit,pB,pTape,prepVisits,readEarly,readHit,yA,yB,yTape,yKept,yEnds,yData,readVisits⟩:=
    texActualLateCodeThreeSelectedPositivePrepareReadbackMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      c entry Bp Bc B0 K m s room mp sp e ep atB align wholeLo shortLo shortHi wholeHi shortChart
      childHeader childChart parentSpan homeChart parentChart ownsA ownsB grant leaseA recordGrant cross
      childLease recordLease opcodeLease parentLease parentRead lease park back shortLease
  have writerB:writerBase.tapeB=c.tapeB:=yTape
  have writerPose:writerBase.headB=Bp+Int.ofNat s:=yB
  have marks0 (j:Fin W.lanes) (i:Nat) (hi:i≤4*L):(word (writerBase.tapeB (writerBase.headB+Int.ofNat i)) j).2=decide (i=center j) := by
    rw [writerB,writerPose]
    exact marked j i hi
  have home0 (i:Nat) (hi:i≤s+4*L):oldHome (stationaryTaggedSlotOld hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr (writerBase.tapeB (Bp+Int.ofNat i)))))))=decide (i=0) := by
    rw [writerB]
    exact writerHome i hi
  have header0 (i:Nat) (hi:i<s):(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld gr (writerBase.tapeB (Bp+Int.ofNat i))))=decide (i+1=s) := by
    rw [writerB]
    exact parentChart i hi
  have write0 (j:Fin W.lanes) (i:Nat) (hi:i<n):grant (writerBase.headB+Int.ofNat (center j-2*m+i)) := by
    rw [writerPose]
    exact writeStationary j i hi
  obtain ⟨writeEarlyV,writeHitV,wA,wB,wTape,wData,wOther,wHdr,wGuide,writeVisits⟩:=
    texActualLateCodeThreeSelectedWriterMeasuredMaterial hN hw ha hA hp hd hh hr gr E hk filler F shortLoB shortHiB oldHome
      c writerBase c.headA Bp K m L s room mp sp rfl yA writerPose center left right wholeLo shortLo shortHi yKept yEnds
      marks0 home0 header0 ownsA ownsB grant (fun i hi=>recordGrant i (by omega)) writerLease write0
  have writeEarly (t:Nat) (ht:t<writerPaid):(run C.writer writerSeed t).state≠Fin.last (11*W.lanes) := by
    intro eq
    exact writeEarlyV t ht (congrArg Fin.val eq)
  have writeHit:(run C.writer writerSeed writerPaid).state=Fin.last (11*W.lanes) := Fin.ext writeHitV
  have choiceRows:C.choose=texOriginalLateDirectZeroChoice (fun w=>shortLoB (F.oldWord w)) :=
    (texActualLateCodeThreeSelectedReceiptTablesMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome).1
  have prepRows:=texActualLateCodeThreePrepareRowCustodyMaterial h0 hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
  have readRows:=texActualLateCodeThreeReadbackRowCustodyMaterial h0 hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
  have writerRows:=texActualLateCodeThreeWriterRowCustodyMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
  have prepHeld : ∀ q x y,Aobs (C.prepared q x y).writeA=Aobs x ∧ Bobs (C.prepared q x y).writeB=Bobs y := by
    intro q x y
    exact ⟨(prepRows.1 q x y).1,congrArg Bobs (prepRows.1 q x y).2⟩
  have readHeld : ∀ q x y,Aobs (C.positive q x y).writeA=Aobs x ∧ Bobs (C.positive q x y).writeB=Bobs y := by
    intro q x y
    exact ⟨(readRows.1 q x y).1,congrArg Bobs (readRows.1 q x y).2⟩
  have writerHeld : ∀ q x y,Aobs (C.writer q x y).writeA=Aobs x ∧ Bobs (C.writer q x y).writeB=Bobs y := by
    intro q x y
    exact ⟨congrArg Aobs (writerRows q x y).1,(writerRows q x y).2⟩
  obtain ⟨_exactOut,_mode,_quiet,_visits,prefixHeld⟩:=
    texActualR6LateCodeThreePositiveCompletePrefixFieldsMaterial W hk C (fun w=>shortLoB (F.oldWord w)) choiceRows rest lift S zero
      nonzero covered Aobs Bobs prepHeld readHeld writerHeld prepSeed prepPaid readPaid writerPaid prepEarly prepHit B0 Bc m e scale mp (Nat.ne_of_gt ep)
      pB pTape align (fun i hi=>(shortChart i hi).1) ownsA ownsB prepVisits
      readEarly readHit readVisits writeEarly writeHit writeVisits
  exact prefixHeld

end TwoTapes.Physical.Preparation
