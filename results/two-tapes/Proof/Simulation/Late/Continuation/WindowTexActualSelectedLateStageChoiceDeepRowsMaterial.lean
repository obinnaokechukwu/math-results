module
public import WindowTexActualLateDirectStageFieldRowsMaterial
public import WindowTexActualR6SelectedLateRangeTwoConcreteBanksMaterial
public import WindowTexActualMovingStageObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual chosen late stage and immediate finite choice preserve
the selected original deepest A and whole B. The selected observer
factors through the native physically permuted old-stage word,
not an assumed current/historical alphabet equality. -/
theorem texActualSelectedLateStageChoiceDeepRowsMaterial {p a b h g:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (h0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h) (kp:0<W.lanes)
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g) :
    let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA b0 hc hb hB hd hh hr hg kp E
    let obs:=fun w:Fin (TexActualSuccessShiftA p a)=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    (∀ q x y,obs (C.stages q x y).writeA=obs x ∧ (C.stages q x y).writeB=y) ∧
    (∀ q x y,obs (C.choose q x y).writeA=obs x ∧ (C.choose q x y).writeB=y) := by
  intro C obs
  let A:=TexActualSuccessShiftA p a
  let old:=fun w:Fin A=>stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) w))
  have factor (x y:Fin A)(eq:old x=old y):obs x=obs y := by
    have left:texActualSelectedFirstStageNavRead hN hw ha hA (old x)=texActualMovingStageNavReadMaterial hN hw ha hA hp x :=
      (texActualSelectedFirstStageAReads hp hN hw ha hA x).2
    have right:texActualSelectedFirstStageNavRead hN hw ha hA (old y)=texActualMovingStageNavReadMaterial hN hw ha hA hp y :=
      (texActualSelectedFirstStageAReads hp hN hw ha hA y).2
    exact congrArg (consumedPackedKeepB h0) (left.symm.trans ((congrArg (texActualSelectedFirstStageNavRead hN hw ha hA) eq).trans right))
  let gr:=texEpochRecordGuidePos hg
  let F:=texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr
  let G:=texActualOuterGuideSlotCounterLens gr F
  let shortB:=fun (w : Fin (TexEpochRecordGuideSize h*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))) =>
    stationarySlotOld (h:=4) (by decide : 0<2)
      (stationarySlotPayload (h:=2*(p*(4*(4*(4*(4*(2*b))))))) (by decide : 0<8)
        (stationarySlotOld (h:=8*(2*(p*(4*(4*(4*(4*(2*b)))))))) gr w))
  let shortA:=texActualSelectedFirstStageShortRead ha hA
  let slotA:=fun w=>rulerLowBit (unitRulerBits (texActualSelectedFirstStageNavRead hN hw ha hA w))
  let home:=fun w : Fin (TexFixedArithFullB p b)=>
    decide (stationarySlotPayload (by decide : 0<2)
      (consumedPackedKeepB b0 (texFixedArithBRead hc hb hp hB hd hr w))=(1:Fin 2))
  let headerLast:=fun w : Fin (TexFixedArithFullB p b)=>
    (texChildHeaderPackedWriter hd).last (unitRulerOld hr w)
  let stage:=texActualR6LateDirectStageTableMaterial hp hd hh hr E kp gr G
    (fun w=>rulerLowBit (shortB w)) (fun w=>rulerHighBit (shortB w))
    (fun w=>rulerLowBit (unitRulerBits (shortA w)))
    (fun w=>rulerHighBit (unitRulerBits (shortA w))) slotA home headerLast
  have stageEq:C.stages=stage:=rfl
  have rows : ∀ q x y,old (C.stages q x y).writeA=old x ∧ (C.stages q x y).writeB=y := by
    rw [stageEq]
    exact texActualLateDirectStageFieldRowsMaterial hp hd hh hr E kp gr G
      (fun w=>rulerLowBit (shortB w)) (fun w=>rulerHighBit (shortB w))
      (fun w=>rulerLowBit (unitRulerBits (shortA w))) (fun w=>rulerHighBit (unitRulerBits (shortA w))) slotA home headerLast
  constructor
  · intro q x y
    have held:=rows q x y
    exact ⟨factor _ _ held.1,held.2⟩
  · have choiceEq:C.choose=texActualLateDirectStagedChoiceTableMaterial
      (fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))):=rfl
    intro q x y
    rw [choiceEq]
    unfold texActualLateDirectStagedChoiceTableMaterial
    split <;> exact ⟨rfl,rfl⟩

end TwoTapes.Physical.Preparation
