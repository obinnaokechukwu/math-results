module
public import WindowTexActualAllMovingWritebackTableMaterial
public import WindowTexActualAllMovingIncomingProtectedRowsMaterial
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualMovingReturnBRowObserverMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualEmittedStationaryLaneMirrorHeldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine emitted cycle writes only selected logical tuples.
The actual raw header token/independent flags survive every row. -/
theorem texActualMovingEmittedGateHeaderRowsMaterial {p a b r k g:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (dir:Motion)
    (low shortHigh flag:Fin (TexActualSuccessShiftA p a)→Bool):
    let cycle:=texOriginalActualEmittedWriteTailTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr (texEpochRecordGuidePos hg) E lane dir low shortHigh
    TexActualBRowObserverMaterial (texOriginalActualEmittedGateTable cycle texOriginalActualEmittedWriteTailDone flag)
      (texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)) := by
  intro cycle
  let obs:=texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)
  have cycleHeld:TexActualBRowObserverMaterial cycle obs:=by
    unfold cycle texOriginalActualEmittedWriteTailTable
    repeat' apply texActualBRowObserverSpliceMaterial
    · intro q x y
      unfold texOriginalActualEmittedOneSlotTable
      split
      · dsimp only
        split
        · exact texActualHeaderDigitMirrorControlFactorMaterial hp hd hh hr (texEpochRecordGuidePos hg) _ _
            (texActualEmittedStationaryLanePutMirrorHeldMaterial hp hd hh hr (texEpochRecordGuidePos hg) E lane _ y)
        · rfl
      · rfl
    · intro q x y
      unfold texOriginalActualEmittedLeaveShortHigh
      repeat' first | rfl | split
    · intro q x y
      unfold taggedSeekTable
      repeat' first | rfl | split
  intro q x y
  unfold texOriginalActualEmittedGateTable
  split
  · split <;> rfl
  · exact cycleHeld _ _ _

theorem texActualMovingEmittedGateARowsMaterial {p a b r k g:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (dir:Motion)
    (low shortHigh flag:Fin (TexActualSuccessShiftA p a)→Bool) :
    let cycle:=texOriginalActualEmittedWriteTailTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr (texEpochRecordGuidePos hg) E lane dir low shortHigh
    ∀ q x y,(texOriginalActualEmittedGateTable cycle texOriginalActualEmittedWriteTailDone flag q x y).writeA=x := by
  intro cycle
  have cycleHeld:TexActualARowObserverMaterial cycle id:=by
    unfold cycle texOriginalActualEmittedWriteTailTable
    repeat' apply texActualARowObserverSpliceMaterial
    all_goals first
      | (intro q x y; unfold texOriginalActualEmittedOneSlotTable; split <;> rfl)
      | (intro q x y; unfold texOriginalActualEmittedLeaveShortHigh; repeat' first | rfl | split)
      | (intro q x y; unfold taggedSeekTable; repeat' first | rfl | split)
  intro q x y
  unfold texOriginalActualEmittedGateTable
  split
  · split <;> rfl
  · exact cycleHeld _ _ _

end TwoTapes.Physical.Preparation
