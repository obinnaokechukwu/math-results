module
public import WindowTexActualFirstReturnCueLocalRawObserverRowsMaterial
public import WindowTexActualFirstReturnCue79MeasuredPrefixObserverMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualFirstReturnSelectedStageAViewMaterial
public import WindowTexActualFirstReturnMirroredShortCapMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original parent fields on every paid prefix of the chosen
cue79 bank. The cap's real first hit and existing short chart supply
its true field custody, and the fixed local cue67 rows hold the
original deepest A and header independently of the selected token.
The theorem does not assert a prospective tail endpoint. -/
theorem texActualFirstReturnCue79ActualPrefixFieldsMaterial {a b p h k g:Nat}
    (hk:0<k) (G:(Fin (k+1) → Bool)≃Fin h) (hg:0<h)
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E:Fin p≃(Fin k → Fin g×Bool))
    (loB hiB:Fin (TexOriginalSharedFrameB p b) → Bool)
    (bp token first last:Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) → Bool)
    (mark:Fin (TexOriginalSharedFrameB p b) → Fin k → Bool)
    (recordEnd:Fin (TexOriginalSharedFrameB p b) → Bool)
    (low:Fin (2*TexSelectedAllocatorFullA p a) → Bool)
    (c:Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (entry:c.state=0) (B0:Int) (m:Nat) (mp:0<m) (pose:c.headB=B0+Int.ofNat (m+1))
    (ownsA ownsB writesA writesB:Int → Prop)
    (approach:∀ i≤2,ownsB (c.headB-Int.ofNat i))
    (leaseA:∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB:∀ i<m,ownsB (B0+Int.ofNat i))
    (caller:∀ i≤2,ownsB (B0+Int.ofNat (m-1)+Int.ofNat i))
    (ruler:∀ i<m,loB (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B0+Int.ofNat i)))=decide (i=0) ∧
      hiB (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B0+Int.ofNat i)))=decide (i+1=m))
    (mirrorGrant:writesB (c.headB-2)) (tailPaid:Nat) :
    let gr:=texEpochRecordGuidePos hg
    let put:=texActualFirstReturnShortCapPutMaterial hp hw ha hA
    let lowCap:=fun w:Fin (2*TexSelectedAllocatorFullA p a)=>
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
    let T:=texActualFirstReturnCue79TableMaterial hk G hg hp hd hh hr E put loB hiB lowCap low bp token first last mark recordEnd
    let seed:=phaseSpliceOldCfg 67 (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c))
    let Aobs:=fun w:Fin (2*TexSelectedAllocatorFullA p a)=>texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide:0<2) w)
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr gr
    let paid:=2+m+(m+m+2)+tailPaid
    ∀ t≤paid,(∀ z,Aobs ((run T seed t).tapeA z)=Aobs (c.tapeA z)) ∧
      ∀ z,Bobs ((run T seed t).tapeB z)=Bobs (c.tapeB z) :=by
  intro gr put lowCap T seed Aobs Bobs paid
  let cap:=texActualFirstReturnMirroredShortCapTableMaterial G hg put loB hiB lowCap
  let capSeed:=phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c)
  let capPaid:=2+m+(m+m+2)
  let tail:=texActualFirstReturnCueLocalTableMaterial hk G hg hp hd hh hr E bp token first last mark recordEnd low
  obtain ⟨capRun,capStop,_,_,_,capKeep,_,_,capRaw,_,_,_,_,_,_⟩:=
    texActualFirstReturnMirroredShortCapMeasuredMaterial G hg hp ha0 hN hw ha hA loB hiB c entry B0 m mp pose ownsA ownsB writesA writesB
      approach leaseA leaseB caller ruler mirrorGrant
  have early:∀ t<capPaid,(run cap capSeed t).state≠phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3)):=by
    intro t ht
    rw [←capStop]
    exact capRun.first t ht
  have capHeld:∀ t≤capPaid,(∀ z,Aobs ((run cap capSeed t).tapeA z)=Aobs (capSeed.tapeA z)) ∧
      ∀ z,Bobs ((run cap capSeed t).tapeB z)=Bobs (capSeed.tapeB z):=by
    intro t ht
    exact ⟨fun z=>(capKeep t ht z).2,fun z=>texActualHeaderDigitRawFactorMaterial hd hr gr _ _ (capRaw t ht z)⟩
  have tailRows:=texActualFirstReturnCueLocalRawObserverRowsMaterial hk G hg hp hd hh hr E bp token first last mark recordEnd low Aobs Bobs
    (fun x y held=>(texActualFirstReturnSelectedStageOldFieldsMaterial hp ha0 hN hw ha hA x y held).2)
    (texActualHeaderDigitRawFactorMaterial hd hr gr) (texActualHeaderDigitTupleFactorMaterial hp hd hh hr gr E)
  exact texActualFirstReturnCue79MeasuredPrefixObserverMaterial cap tail capSeed capPaid tailPaid Aobs Bobs early capStop capHeld tailRows

end TwoTapes.Physical.Preparation
