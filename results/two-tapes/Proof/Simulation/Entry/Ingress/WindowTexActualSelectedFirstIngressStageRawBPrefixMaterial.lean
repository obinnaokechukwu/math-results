module
public import WindowTexActualFirstDirectInitialAndBranchPermanentRowsMaterial
public import WindowTexActualSelectedCleanFirstDirectConcreteBanksMaterial
public import WindowTexActualRootSelectedDeepAReplaceMaterial
public import WindowTexActualLateProjectedRowRunCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualSelectedFirstIngressStageRawBPrefixMaterial {p a b k h g:Nat}
    (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<h) (kp:0<k) (D:(Fin (k+1) → Bool)≃Fin h) (E:Fin p≃TexOriginalLogicalRecord k g)
    (seed:Configuration (texActualR6FirstDirectStageModeCountMaterial k)
      (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) :
    let C : TexActualR6FirstDirectFixedBanksMaterial k (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize h*TexFixedArithFullB p b):=
      texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E
    let gr : 0<TexEpochRecordGuideSize h:=texEpochRecordGuidePos hg
    let rawObs : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b) → Fin (TexFixedArithFullB p b):=
      stationarySlotOld (p:=TexEpochRecordGuideSize h) (h:=TexFixedArithFullB p b) gr
    ∀ t (z:Int),rawObs ((run C.stage seed t).tapeB z)=rawObs (seed.tapeB z) :=by
  intro C gr rawObs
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
  have stageRows:∀ (q:Fin (texActualR6FirstDirectStageModeCountMaterial k)) (x:Fin A) (y:Fin B),
      rawObs (C.stage q x y).writeB=rawObs y:=by
    intro q x y
    have h:=texActualFirstDirectInitialStagePermanentRowsMaterial hp hd hh hr E kp hg gr G D
      (fun w=>rulerLowBit (shortB w)) (fun w=>rulerHighBit (shortB w))
      (fun w=>rulerLowBit (unitRulerBits (shortA w))) (fun w=>rulerHighBit (unitRulerBits (shortA w))) slotA home headerLast q x y
    exact h.2
  intro t z
  exact (texActualLateProjectedRowRunCustodyMaterial C.stage (fun _=>()) rawObs
      (fun q x y=>⟨rfl,stageRows q x y⟩) seed t).2 z
end TwoTapes.Physical.Preparation
