module
public import WindowTexActualLateReadbackAfterMeasuredInletMaterial
public import WindowTexActualLateCodeThreeCompactReadbackReturnMaterial
public import WindowTexOriginalLateDirectRecordHighToPositiveReturnedRecord
public import WindowTexOriginalLateDirectRecordHighToZeroReturnedRecord
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual positive code3 readback from the prepared high. The
inlet, readback and compact parent return are literal fixed banks.
All actual old/raw A and B and external endpoint survive, and the
writer consumes exactly the reached returned-record payload. -/
theorem texActualLateCodeThreePositiveReadbackMeasuredMaterial {p h b r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (low:Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (childFirst childLast parentHome parentLast:Fin (r*TexOriginalSharedFrameB p b)→Bool)
    (c:Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b)) (entry:c.state=0)
    (Aj Bp Bc:Int) (m s:Nat) (sp:0<s) (e:Nat) (ep:0<e)
    (atA:c.headA=Aj+Int.ofNat (4*m)) (atB:c.headB=Bc-2)
    (lowChart:∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → low (c.tapeA z)=decide (z=Aj))
    (oldFactor:∀ x y,stationaryTaggedSlotOld hp (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp x)=
      stationaryTaggedSlotOld hp (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp y)→low x=low y)
    (ends:∀ i<4*m+1,stationarySlotPayload (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))=
      if i+1=4*m+1 then (1:Fin 2) else 0)
    (childHeader:∀ i<e,childLast (c.tapeB (Bc+Int.ofNat i))=decide (i+1=e))
    (childChart:∀ i<e,childFirst (c.tapeB (Bc+Int.ofNat i))=decide (i=0))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → parentHome (c.tapeB z)=decide (z=Bp))
    (parentChart:∀ i<s,parentLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → ownsA z)
    (recordGrant:∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ grant (Aj+Int.ofNat i))
    (cross:∀ i≤2,ownsB (Bc-2+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (recordLease:∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i))
    (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i)) :
    let rewindA:=texOriginalWritebackParkedALeftTable (b:=r*TexOriginalSharedFrameB p b) low
    let inward:=phaseSpliceTable rewindA texParentTwoStepBIngress (1:Fin 2) (0:Fin 3)
    let inlet:=phaseSpliceTable inward (unaryBHeaderExitTable childLast) (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin 2)
    let inletSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 c)
    let inletStop:=phaseSpliceNewMode 5 (1:Fin 2)
    let AV:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp
    let copy:=texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable AV
      (texOriginalLateDirectReadbackTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr))
    let body:=phaseSpliceTable inlet copy inletStop (0:Fin 2)
    let bodySeed:=phaseSpliceOldCfg 2 inletSeed
    let bodyPaid:=(((4*m+1)+2)+e)+(4*m+1)
    let edge:=phaseSpliceTable (texOriginalLateDirectCoupledRewind low) (texOriginalLateDirectChildHeaderBack childFirst)
      (1:Fin 2) (0:Fin 3)
    let suffix:=texOriginalCallerSkipSplice edge (texDirectSuffixStationaryInletTable parentHome parentLast)
      (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin 3)
    let suffixStart:=phaseSpliceOldMode 3 (phaseSpliceOldMode 3 (0:Fin 2))
    let T:=phaseSpliceTable body suffix (phaseSpliceNewMode 7 (1:Fin 2)) suffixStart
    let seed:=phaseSpliceOldCfg 8 bodySeed
    let suffixPaid:=((4*m+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s)
    let paid:=bodyPaid+suffixPaid
    let y:=run T seed paid
    let datum:=fun i=>stationaryTaggedSlotData hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr (c.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))
    (∀ t<paid,(run T seed t).state≠(16:Fin 17)) ∧
    y.state=(16:Fin 17) ∧ y.headA=Aj ∧ y.headB=Bp+Int.ofNat s ∧ y.tapeB=c.tapeB ∧
    (∀ z,stationaryTaggedSlotOld hp (V (y.tapeA z))=stationaryTaggedSlotOld hp (V (c.tapeA z))) ∧
    (∀ z,stationarySlotPayload (by decide : 0<2) (y.tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ i<4*m+1,stationaryTaggedSlotData hp (V (y.tapeA (Aj+Int.ofNat i)))=datum i) ∧
    (∀ z,(∀ i<4*m+1,z≠Aj+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    ∀ t≤paid,ownsA (run T seed t).headA ∧ ownsB (run T seed t).headB := by
  intro rewindA inward inlet inletSeed inletStop AV V copy body bodySeed bodyPaid edge suffix suffixStart T seed suffixPaid paid y datum
  have first:=texOriginalLateDirectRecordHighToPositiveReturnedRecord low childLast c entry Aj Bc m e ep atA atB lowChart childHeader
    ownsA ownsB leaseA cross childLease
  have bodyRun:=texActualLateReadbackAfterMeasuredInletMaterial hp hd hh hr gr inlet inletSeed (((4*m+1)+2)+e) inletStop
    Aj (Bc+Int.ofNat e) (4*m+1) (by omega) ownsA ownsB grant first ends
      (fun i hi=>recordGrant i (by omega)) (fun i hi=>recordLease i (by omega))
  let z:=run body bodySeed bodyPaid
  obtain ⟨bodyEarly,bodyHit,zA,zB,zTape,zOld,zEndpoint,zData,zExterior,zVisits⟩:=bodyRun
  have actualA:z.headA=Aj+Int.ofNat (4*m) := by
    change z.headA=Aj+Int.ofNat (4*m+1-1) at zA
    rw [Nat.add_sub_cancel] at zA
    exact zA
  have actualB:z.headB=(Bc+Int.ofNat e)+Int.ofNat (4*m) := by
    change z.headB=(Bc+Int.ofNat e)+Int.ofNat (4*m+1-1) at zB
    rw [Nat.add_sub_cancel] at zB
    exact zB
  let x:=phaseSpliceView (0:Fin 2) z
  have xLow (i:Nat) (hi:i≤4*m) : low (x.tapeA (Aj+Int.ofNat i))=decide (i=0) := by
    have nonneg:0≤Int.ofNat i:=Int.natCast_nonneg _
    have cap:Int.ofNat i≤Int.ofNat (4*m):=Int.ofNat_le.mpr hi
    have read:=lowChart (Aj+Int.ofNat i) (by omega) (by omega)
    have factor:low (x.tapeA (Aj+Int.ofNat i))=low (c.tapeA (Aj+Int.ofNat i)) :=
      oldFactor _ _ (zOld _)
    rw [factor,read]
    apply decide_eq_decide.mpr
    constructor
    · intro eq
      have castEq:Aj+Int.ofNat i=Aj+Int.ofNat 0:=eq.trans (Int.add_zero _).symm
      exact Int.ofNat_inj.mp (Int.add_left_cancel castEq)
    · intro zero
      subst i
      exact Int.add_zero _
  have sameB:x.tapeB=c.tapeB := zTape
  have homeNow (w:Int) (lo:Bp≤w) (hi:w≤Bc-2) : parentHome (x.tapeB w)=decide (w=Bp) := by
    rw [sameB]
    exact homeChart w lo hi
  have parentNow (i:Nat) (hi:i<s) : parentLast (x.tapeB (Bp+Int.ofNat i))=decide (i+1=s) := by
    rw [sameB]
    exact parentChart i hi
  have childNow (i:Nat) (hi:i<e) : childFirst (x.tapeB (Bc+Int.ofNat i))=decide (i=0) := by
    rw [sameB]
    exact childChart i hi
  have reverse:=texActualLatePositiveCompactReadbackReturnMaterial low childFirst parentHome parentLast x rfl Aj Bp Bc (4*m) e s ep sp
    actualA actualB xLow childNow parentSpan homeNow parentNow ownsA ownsB (fun i hi=>(recordGrant i hi).1)
    recordLease childLease opcodeLease parentLease parentRead
  have firstBank:TexOriginalMeasuredWriteBank body bodySeed bodyPaid z ownsA ownsB := by
    refine ⟨?_,rfl,zVisits⟩
    rw [show z.state=phaseSpliceNewMode 7 (1:Fin 2) from bodyHit]
    exact bodyEarly
  let last:=run suffix (phaseSpliceView suffixStart z) suffixPaid
  have sameSeed:phaseSpliceView suffixStart z=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 3 x) := rfl
  have finalRun:last=⟨phaseSpliceNewMode 5 (2:Fin 3),z.tapeA,z.tapeB,Aj,Bp+Int.ofNat s⟩ := reverse.2.1
  have lastMode:last.state=phaseSpliceNewMode 5 (2:Fin 3) := congrArg Configuration.state finalRun
  have secondBank:TexOriginalMeasuredWriteBank suffix (phaseSpliceView suffixStart z) suffixPaid last ownsA ownsB := by
    refine ⟨?_,rfl,?_⟩
    · rw [lastMode,sameSeed]
      exact reverse.1
    · rw [sameSeed]
      exact reverse.2.2
  have joined:=texOriginalMeasuredWriteBankAppend body suffix bodySeed z suffixStart last bodyPaid suffixPaid
    (by dsimp [suffixPaid]; omega) ownsA ownsB firstBank secondBank
  rw [show z.state=phaseSpliceNewMode 7 (1:Fin 2) from bodyHit] at joined
  have exactEnd:y=phaseSpliceNewCfg 9 last := joined.atStop
  have finalMode:(phaseSpliceNewCfg 9 last).state=(16:Fin 17) := by
    change phaseSpliceNewMode 9 last.state=_
    rw [lastMode]
    rfl
  have firstness:∀ t<paid,(run T seed t).state≠(16:Fin 17) := by
    have h:=joined.first
    rw [finalMode] at h
    exact h
  refine ⟨firstness,?_,?_,?_,?_,?_,?_,?_,?_,joined.visits⟩
  · rw [exactEnd]
    exact finalMode
  · rw [exactEnd,finalRun]
    rfl
  · rw [exactEnd,finalRun]
    rfl
  · rw [exactEnd,finalRun]
    exact zTape
  · intro w
    rw [exactEnd,finalRun]
    exact zOld w
  · intro w
    rw [exactEnd,finalRun]
    exact zEndpoint w
  · intro i hi
    rw [exactEnd,finalRun]
    exact zData i hi
  · intro w away
    rw [exactEnd,finalRun]
    exact zExterior w away


end TwoTapes.Physical.Preparation
