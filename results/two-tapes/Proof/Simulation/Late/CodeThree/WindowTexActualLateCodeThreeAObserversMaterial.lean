module
public import WindowTexOriginalLateDirectActualResetFields
public import WindowTexActualMovingStageObserversMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Current physical writeback view stores both actual tags and the
original header under its selected payload. The old field decoder
reads exactly that true raw header, not the record endpoint or data. -/
def texActualLateCodeThreeOldDeepMaterial {a:Nat} (hA:0<TexActualDetectorDeepRawA a)
    (w:Fin (2*(2*TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)))) : Fin (TexActualDetectorDeepRawA a) :=
  texHeaderBody hA (stationarySlotOld (by decide : 0<2) (stationarySlotOld (by decide : 0<2) w))

def texActualLateCodeThreeOldNavMaterial {a:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (w:Fin (2*(2*TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)))) :=
  unitRulerOld hN (unitRulerOld hw (unitRulerOld ha (texActualLateCodeThreeOldDeepMaterial hA w)))

def texActualLateCodeThreeOldShortMaterial {a:Nat}
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (w:Fin (2*(2*TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)))) :=
  unitRulerBits (unitRulerOld ha (texActualLateCodeThreeOldDeepMaterial hA w))

theorem texActualLateCodeThreeOldDeepFactorsMaterial {p a:Nat} (hp:0<p) (hA:0<TexActualDetectorDeepRawA a)
    (w:Fin (TexActualSuccessShiftA p a)) :
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
    let old:=stationaryTaggedSlotOld hp (V w)
    texActualLateCodeThreeOldDeepMaterial hA old=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w) := by
  intro V old
  have view:old=
    stationarySlotWord (stationarySlotPayload (by decide : 0<2) (stationarySlotOld (by decide : 0<2) w))
      (stationarySlotWord
        (stationarySlotPayload (by decide : 0<2) (stationarySlotOld (by decide : 0<2) (stationarySlotOld (by decide : 0<2) w)))
        (stationarySlotOld hp (stationarySlotOld (by decide : 0<2)
          (stationarySlotOld (by decide : 0<2) (stationarySlotOld (by decide : 0<2) w))))) :=
    (texOriginalLateDirectWritebackAViewFields hp w).2.2
  unfold texActualLateCodeThreeOldDeepMaterial
  rw [view]
  simp only [stationarySlotOld_word]
  rfl

theorem texActualLateCodeThreeChosenAObserversMaterial {p a:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (w:Fin (TexActualSuccessShiftA p a)) :
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
    let old:=stationaryTaggedSlotOld hp (V w)
    texActualLateCodeThreeOldNavMaterial hN hw ha hA old=texActualMovingStageNavReadMaterial hN hw ha hA hp w ∧
    texActualLateCodeThreeOldShortMaterial ha hA old=texActualDetectorFixedShortRead hp ha hA w := by
  intro V old
  have exactDeep:texActualLateCodeThreeOldDeepMaterial hA old=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w) :=
    texActualLateCodeThreeOldDeepFactorsMaterial hp hA w
  constructor
  · unfold texActualLateCodeThreeOldNavMaterial
    rw [exactDeep]
    rfl
  · unfold texActualLateCodeThreeOldShortMaterial
    rw [exactDeep]
    rfl

end TwoTapes.Physical.Preparation
