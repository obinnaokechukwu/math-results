module
public import WindowTexActualFirstDirectInitialAndBranchPermanentRowsMaterial
public import WindowTexActualSelectedCleanFirstDirectConcreteBanksMaterial
public import WindowTexActualRootSelectedDeepAReplaceMaterial
public import WindowTexActualLateProjectedRowRunCustodyMaterial
public import WindowTexActualSelectedFirstIngressDeepAFactorsMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualMeasuredMountedPrefixObserverJoinMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualSelectedFirstIngressRawAFactoredRowsMaterial {p a b k h g:Nat}{alpha:Type}
    (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<h) (kp:0<k) (D:(Fin (k+1) → Bool)≃Fin h) (E:Fin p≃TexOriginalLogicalRecord k g)
    (C : TexActualR6FirstDirectFixedBanksMaterial k (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (same : C=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E)
    (obs : Fin (2*TexSelectedAllocatorFullA p a) → alpha)
    (oldFactor:∀ x y,
      stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide:0<2) x))=
      stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide:0<2) y)) → obs x=obs y)
    (donorFactor:∀ x y,texActualDonorProtectedMaterial hp hA x=texActualDonorProtectedMaterial hp hA y → obs x=obs y) :
    ∀ q (x:Fin (2*TexSelectedAllocatorFullA p a)) (y:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)),
      obs (texActualR6FirstDirectFixedIngressTableMaterial C q x y).writeA=obs x :=by
  subst C
  let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E
  let gr:=texEpochRecordGuidePos hg
  let A:=2*TexSelectedAllocatorFullA p a
  let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
  let F:=texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr
  let G:=texActualOuterGuideSlotCounterLens gr F
  let shortB:=fun (w:Fin (TexEpochRecordGuideSize h*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))) =>
    stationarySlotOld (h:=4) (by decide:0<2)
      (stationarySlotPayload (h:=2*(p*(4*(4*(4*(4*(2*b))))))) (by decide:0<8)
        (stationarySlotOld (h:=8*(2*(p*(4*(4*(4*(4*(2*b)))))))) gr w))
  let shortA:=texActualSelectedFirstStageShortRead ha hA
  let slotA:=fun w=>rulerLowBit (unitRulerBits (texActualSelectedFirstStageNavRead hN hw ha hA w))
  let home:=fun w:Fin (TexFixedArithFullB p b)=>decide (stationarySlotPayload (by decide:0<2)
      (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hd hr w))=(1:Fin 2))
  let headerLast:=fun w:Fin (TexFixedArithFullB p b)=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr w)
  let outerHome:=fun w:Fin B=>home (stationarySlotOld gr w)
  let outerLast:=fun w:Fin B=>headerLast (stationarySlotOld gr w)
  let guide:=fun w:Fin B=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
  let shelf:=fun w:Fin B=>texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr w)
  let live:=fun w=>unaryShortShelfActive hb (shelf w)
  let lowExp:=fun w=>unaryShortShelfFirst (shelf w)
  let highExp:=fun w=>unaryShortShelfLast (shelf w)
  let lowDecode:=fun (t:Fin 2×Fin 2×Fin 2×Fin p×Fin (TexActualDetectorDeepRawA a))=>
    rulerLowBit (unitRulerBits (unitRulerOld hN (unitRulerOld hw (unitRulerOld ha t.2.2.2.2))))
  let slotLow:=fun w=>lowDecode (texActualDonorProtectedMaterial hp hA w)
  have stageRows:∀ (q:Fin (texActualR6FirstDirectStageModeCountMaterial k)) (x:Fin A) (y:Fin B),
      obs (C.stage q x y).writeA=obs x:=by
    intro q x y
    have h:=texActualFirstDirectInitialStagePermanentRowsMaterial hp hd hh hr E kp hg gr G D
      (fun w=>rulerLowBit (shortB w)) (fun w=>rulerHighBit (shortB w))
      (fun w=>rulerLowBit (unitRulerBits (shortA w))) (fun w=>rulerHighBit (unitRulerBits (shortA w))) slotA home headerLast q x y
    exact oldFactor _ _ h.1
  have chooseRows:∀ q x y,obs (C.choose q x y).writeA=obs x:=by
    intro q x y
    change obs (texActualFirstIngressChoiceTableMaterial (fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide:0<2) w)))) q x y).writeA=obs x
    unfold texActualFirstIngressChoiceTableMaterial
    split
    · split <;> rfl
    · rfl
  have positiveRows:∀ q x y,obs (C.positive q x y).writeA=obs x:=by
    intro q x y
    have h:=texActualFirstDirectPositiveBranchPermanentRowsMaterial hp hA hd hh hr hg outerHome live lowExp highExp outerLast guide lowDecode q x y
    exact donorFactor _ _ h
  have zeroRows:∀ q x y,obs (C.zero q x y).writeA=obs x:=by
    intro q x y
    exact congrArg obs (texActualFirstDirectZeroBranchPermanentRowsMaterial hp hd hh hr hg guide slotLow q x y)
  have allRows:∀ q x y,obs (texActualR6FirstDirectFixedIngressTableMaterial C q x y).writeA=obs x:=by
    unfold texActualR6FirstDirectFixedIngressTableMaterial
    apply texActualLateDirectASpliceRowsMaterial _ _ _ _ obs
    · apply texActualLateDirectASpliceRowsMaterial _ _ _ _ obs
      · exact texActualLateDirectASpliceRowsMaterial _ _ _ _ obs stageRows chooseRows
      · exact positiveRows
    · exact zeroRows
  exact allRows
end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Read the real permanent A word on every physical paid prefix
of this selected C; the fixed bank equality is compile-time and
the actual local seed is retained, never a new run witness. -/
theorem texActualSelectedFirstIngressDeepARunMaterial {p a b k h g:Nat}
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<h) (kp:0<k) (D:(Fin (k+1) → Bool)≃Fin h) (E:Fin p≃TexOriginalLogicalRecord k g)
    (C:TexActualR6FirstDirectFixedBanksMaterial k (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (same:C=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E)
    (seed:Configuration (texActualR6FirstDirectIngressModeCountMaterial k)
      (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) :
    let obs:=texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp
    ∀ t z,obs ((run (texActualR6FirstDirectFixedIngressTableMaterial C) seed t).tapeA z)=obs (seed.tapeA z) :=by
  intro obs t z
  have factors:=texActualSelectedFirstIngressDeepAFactorsMaterial ha0 hp hN hw ha hA
  have rows:=texActualSelectedFirstIngressRawAFactoredRowsMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E
    C same obs factors.1 factors.2
  exact (texActualLateProjectedRowRunCustodyMaterial (texActualR6FirstDirectFixedIngressTableMaterial C)
    obs (fun _=>()) (fun q x y=>⟨rows q x y,rfl⟩) seed t).1 z

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Same actual first ingress join. The preceding startup supplies
its measured original permanent A and token/first/last observations;
the actual local C replay supplies the same physical tapes and the
actual raw B exterior. No choice of a second child or clock. -/
theorem texActualSelectedFirstIngressJoinedOriginalFieldsMaterial {q p a b k h g:Nat}
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<h) (kp:0<k) (D:(Fin (k+1) → Bool)≃Fin h) (E:Fin p≃TexOriginalLogicalRecord k g)
    (C:TexActualR6FirstDirectFixedBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (same:C=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E)
    (S:Table q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (c:Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (seed:Configuration (texActualR6FirstDirectIngressModeCountMaterial k)
      (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (mode:Fin (texActualR6FirstDirectIngressModeCountMaterial k)→Fin q)
    (prePaid localPaid s:Nat) (Bp cutoff:Int) :
    let Aobs:=texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)
    let R:=run S c
    let U:=run (texActualR6FirstDirectFixedIngressTableMaterial C) seed
    (∀ t≤localPaid,R (prePaid+t)=⟨mode (U t).state,(U t).tapeA,(U t).tapeB,(U t).headA,(U t).headB⟩) →
    (∀t≤prePaid,∀z,Aobs ((R t).tapeA z)=Aobs (c.tapeA z)) →
    (∀t≤prePaid,∀z,(Bobs ((R t).tapeB z)).1=(Bobs (c.tapeB z)).1 ∧
      rulerLowBit (Bobs ((R t).tapeB z)).2=rulerLowBit (Bobs (c.tapeB z)).2 ∧
      rulerHighBit (Bobs ((R t).tapeB z)).2=rulerHighBit (Bobs (c.tapeB z)).2) →
    (∀t≤localPaid,∀z,z<cutoff → stationarySlotOld (texEpochRecordGuidePos hg) ((U t).tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) ((R prePaid).tapeB z)) →
    (∀i<s,Bp+Int.ofNat i<cutoff) →
    (∀t≤prePaid+localPaid,∀z,Aobs ((R t).tapeA z)=Aobs (c.tapeA z)) ∧
    (∀t≤prePaid+localPaid,∀i<s,Bobs ((R t).tapeB (Bp+Int.ofNat i))=Bobs (c.tapeB (Bp+Int.ofNat i))) :=by
  intro Aobs Bobs R U replay beforeA beforeB rawBelow address
  let T:=texActualR6FirstDirectFixedIngressTableMaterial C
  have localDeep:=texActualSelectedFirstIngressDeepARunMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E C same seed
  have seam:=replay 0 (Nat.zero_le _)
  rw [Nat.add_zero] at seam
  have seedB:(R prePaid).tapeB=seed.tapeB:=congrArg Configuration.tapeB seam
  have bits : ∀ x y:Fin 4,rulerLowBit x=rulerLowBit y → rulerHighBit x=rulerHighBit y → x=y:=by decide
  have beforeHeader (t:Nat)(ht:t≤prePaid)(z:Int)(_hz:z<cutoff):Bobs ((R t).tapeB z)=Bobs (c.tapeB z):=by
    obtain ⟨token,first,last⟩:=beforeB t ht z
    exact Prod.ext token (bits _ _ first last)
  have afterHeader (t:Nat)(ht:t≤localPaid)(z:Int)(hz:z<cutoff):Bobs ((U t).tapeB z)=Bobs (seed.tapeB z):=by
    apply texActualHeaderDigitRawFactorMaterial
    rw [←seedB]
    exact rawBelow t ht z hz
  have deep:=texActualMeasuredMountedPrefixObserverJoinMaterial S T c seed mode prePaid localPaid
    (fun d z=>Aobs (d.tapeA z)) (fun d z=>Aobs (d.tapeA z)) (fun _=>True) replay
    (fun _ _=>rfl) (fun t ht z _=>beforeA t ht z) (fun t _ z _=>localDeep t z)
  have header:=texActualMeasuredMountedPrefixObserverJoinMaterial S T c seed mode prePaid localPaid
    (fun d z=>Bobs (d.tapeB z)) (fun d z=>Bobs (d.tapeB z)) (fun z=>z<cutoff) replay
    (fun _ _=>rfl) beforeHeader afterHeader
  exact ⟨fun t ht z=>deep t ht z trivial,fun t ht i hi=>header t ht _ (address i hi)⟩

end TwoTapes.Physical.Preparation
