module
public import WindowTexActualMovingEntryTailTablesMaterial
public import WindowTexOriginalActualMovingFindsSiblingHeader
public import WindowTexOriginalActualMovingReturnCodeAuthor
public import WindowTexActualMovingReinstallHeaderBranchMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal fixed common 26-mode moving entry controller.
Both reached measured terminals route to the existing child
startup gate, not to different recursive tables. -/
def texOriginalActualMovingFullEntryTable {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    : Table 26 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
  let seek:=phaseSpliceTable (texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) guide)
    (texOriginalActualMovingCrossToChild (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (1:Fin 2) (0:Fin 2)
  let code:=texOriginalActualMovingReturnCodeTable (a:=TexActualSuccessShiftA p a) hr D hg
  let reheader:=texActualMovingReinstallHeaderBranchTableMaterial (a:=TexActualSuccessShiftA p a) hd hr D hg
  let read:=phaseSpliceTable (phaseSpliceTable seek code (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 3))
    reheader (phaseSpliceNewMode 4 (2:Fin 3)) (0:Fin 3)
  let pos:=texOriginalActualMovingEntryTailPositiveTable hp hd hh hr hg D E slotLow H.first
  let neg:=texOriginalActualMovingEntryTailZeroTable hp hd hh hr hg D E slotLow
  let posGate:=phaseSpliceNewMode 7 (1:Fin 3)
  let negGate:=phaseSpliceNewMode 7 (2:Fin 3)
  phaseSpliceTable (phaseSpliceTable read pos posGate (0:Fin 10)) neg (phaseSpliceOldMode 10 negGate) (0:Fin 6)

def texOriginalActualMovingPositiveEntryStop : Fin 26 :=
  phaseSpliceOldMode 6 (phaseSpliceNewMode 10 (phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))))
def texOriginalActualMovingZeroEntryStop : Fin 26 :=
  phaseSpliceNewMode 20 (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2)))

theorem texOriginalActualMovingEntryStopValues :
    texOriginalActualMovingPositiveEntryStop.val=19 ∧ texOriginalActualMovingZeroEntryStop.val=25 := by
  exact ⟨rfl,rfl⟩

end TwoTapes.Physical.Preparation
