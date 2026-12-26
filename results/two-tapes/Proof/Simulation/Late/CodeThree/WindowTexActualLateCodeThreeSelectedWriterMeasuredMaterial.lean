module
public import WindowTexActualLateCodeThreePreparedAChartMaterial
public import WindowTexActualLateCodeThreeSelectedReceiptTablesMaterial
public import WindowTexActualCarrierFailedDirectWriterVisitsMaterial
public import WindowTexOriginalActualCarrierFailedDirectStationaryOutput
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected code3 writer from the true reached returned
record. The original painted A chart is transferred by the actual
old-word custody of prepare/readback, while the independently
authored outer endpoint and restored stationary mark remain real
physical fields. The complete writer is the selected fixed table. -/
theorem texActualLateCodeThreeSelectedWriterMeasuredMaterial {p a b r k g raw Q:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (kPos:0<k) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool)
    (c:Configuration Q (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b))
    (y:Configuration 6 (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b))
    (Aj Bp:Int) (K m L s:Nat) (room:8≤K) (mp:0<m) (sp:0<s)
    (entry:y.state=5) (atA:y.headA=Aj) (pose:y.headB=Bp+Int.ofNat s)
    (center:Fin k→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (wholeLo:∀ i<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c.tapeA (Aj+Int.ofNat i))))=decide (i=0))
    (shortLo:∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA
       (c.tapeA (Aj+Int.ofNat i)))=decide (i=0))
    (shortHi:∀ i<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
       (c.tapeA (Aj+Int.ofNat i)))=decide (i+1=m))
    (kept:∀ z,stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (y.tapeA z))=
      stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (c.tapeA z)))
    (ends:∀ i<4*m+1,stationarySlotPayload (by decide : 0<2) (y.tapeA (Aj+Int.ofNat i))=
      if i+1=4*m+1 then (1:Fin 2) else 0)
    (marked:∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (y.tapeB (y.headB+Int.ofNat i))) j).2=decide (i=center j))
    (home:∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (y.tapeB (Bp+Int.ofNat i)))))))=decide (i=0))
    (header:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (y.tapeB (Bp+Int.ofNat i))))=
      decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (aLease:∀ i<4*m+1,ownsA (Aj+Int.ofNat i) ∧ grant (Aj+Int.ofNat i))
    (bLease:∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary:∀ j i,i<4*m+1→grant (y.headB+Int.ofNat (center j-2*m+i))) :
    let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
    let n:=4*m+1
    let bill:=fun j:Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let seed:=texOriginalFailedDirectSerialCfg (⟨0,kPos⟩:Fin k) (texOriginalDirectSuffixSourceCfg y)
    let R:=run C.writer seed
    let total:=(List.ofFn bill).sum
    let out:=R total
    let addr:=fun (j:Fin k) i=>y.headB+Int.ofNat (center j-2*m+i)
    let word:=fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    (∀ t<total,(R t).state.val≠11*k) ∧ out.state.val=11*k ∧
    out.headA=Aj ∧ out.headB=Bp+Int.ofNat s ∧ out.tapeA=y.tapeA ∧
    (∀ j i,i<n→word (out.tapeB (addr j i)) j=
      E (stationaryTaggedSlotData hp (V (y.tapeA (Aj+Int.ofNat i)))) j) ∧
    (∀ j z,(∀ i<n,z≠addr j i)→word (out.tapeB z) j=word (y.tapeB z) j) ∧
    (∀ i<s,out.tapeB (Bp+Int.ofNat i)=y.tapeB (Bp+Int.ofNat i)) ∧
    (∀ t z,stationarySlotPayload gr ((R t).tapeB z)=stationarySlotPayload gr (y.tapeB z)) ∧
    ∀ t≤total,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro C V n bill seed R total out addr word
  let slotShortLo:=fun w=>rulerLowBit (texActualLateCodeThreeOldShortMaterial ha hA w)
  let slotShortHi:=fun w=>rulerHighBit (texActualLateCodeThreeOldShortMaterial ha hA w)
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualLateCodeThreeOldNavMaterial hN hw ha hA w))
  let headerLast:=fun w:Fin (TexOriginalSharedFrameB p b)=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr w)
  obtain ⟨_,_,whole,sl,sh⟩:=texActualLateCodeThreePreparedAChartMaterial hN hw ha hA hp c y Aj K m room mp
    wholeLo shortLo shortHi kept
  have lo0 (i:Nat) (hi:i<m):slotShortLo (stationaryTaggedSlotOld hp (V (y.tapeA (y.headA+Int.ofNat i))))=decide (i=0) := by
    rw [atA]
    exact sl i hi
  have hi0 (i:Nat) (hi:i<m):slotShortHi (stationaryTaggedSlotOld hp (V (y.tapeA (y.headA+Int.ofNat i))))=decide (i+1=m) := by
    rw [atA]
    exact sh i hi
  have slot0 (i:Nat) (hi:i<n):slotLow (stationaryTaggedSlotOld hp (V (y.tapeA (y.headA+Int.ofNat i))))=decide (i=0) := by
    rw [atA]
    exact whole i hi
  have end0 (i:Nat) (hi:i<n):stationarySlotPayload (by decide:0<2) (y.tapeA (y.headA+Int.ofNat i))=
      (if i+1=n then (1:Fin 2) else 0) := by
    rw [atA]
    exact ends i hi
  have a0 (i:Nat) (hi:i<n):ownsA (y.headA+Int.ofNat i) ∧ grant (y.headA+Int.ofNat i) := by
    rw [atA]
    exact aLease i hi
  obtain ⟨st,ha0,hb,tape,copied,other,_,hdr,guide⟩:=
    texOriginalActualCarrierFailedDirectStationaryOutput (h:=TexActualDetectorDeepRawA a) hp hd hh hr E kPos gr
      y Bp s m L sp mp entry pose center left right slotShortLo slotShortHi slotLow oldHome headerLast
      lo0 hi0 slot0 end0 marked home header ownsA ownsB grant a0 bLease writeStationary
  obtain ⟨early,visits⟩:=
    texActualCarrierFailedDirectWriterVisitsMaterial (h:=TexActualDetectorDeepRawA a) hp hd hh hr E kPos gr
      y Bp s m L sp mp entry pose center left right slotShortLo slotShortHi slotLow oldHome headerLast
      lo0 hi0 slot0 end0 marked home header ownsA ownsB grant a0 bLease writeStationary
  refine ⟨early,st,ha0.trans atA,hb.trans pose,tape,?_,other,hdr,guide,visits⟩
  intro j i hi
  have f:=copied j i hi
  rw [atA] at f
  exact f

end TwoTapes.Physical.Preparation
