module
public import WindowTexActualMovingReturnWholeReauthorPutMaterial
public import WindowTexOriginalLateDirectActuallyReachesParentShortHigh
public import WindowTexOriginalParentActuallyRepaintsSlotAndBothHome
public import WindowTexActualSuccessShiftCapPairMaterial
public import WindowTexOriginalDirectActuallyClearsAndAuthorsRecordHigh
public import WindowTexActualMovingReadbackAfterHeaderTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal existing repaint rows with firstSlot=false for moving
siblings. K is fixed before execution. No new navigation model. -/
def texOriginalActualMovingRepaintTable {K p a b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p)  (loB hiB : Fin b → Bool)
    : Table (3+(K+11)+3) (TexActualSuccessShiftA p a) b :=
  let whole := texActualMovingReturnWholeReauthorPutMaterial h0 hN hw ha hA hp false
  let short := texActualMovingNextSlotShortPutMaterial hw ha hA hp
  let nav := texActualMovingStageNavReadMaterial hN hw ha hA hp
  let shortRead := texActualDetectorFixedShortRead hp ha hA
  let slotLo := fun w=>rulerLowBit (unitRulerBits (nav w))
  let shortLo := fun w=>rulerLowBit (shortRead w)
  let build := fun (N : Nat) (put : Fin (TexActualSuccessShiftA p a) → Bool → Bool → Fin (TexActualSuccessShiftA p a)) low=>
    phaseSpliceTable (texSlotKNavTable N put loB hiB)
      (phaseSpliceTable (texOriginalWritebackParkedALeftTable (b:=b) low)
        (texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) hiB) (1:Fin 2) (0:Fin 2))
      (Fin.last N) (phaseSpliceOldMode 2 (0:Fin 2))
  let A := build K whole slotLo
  let B := build 1 short shortLo
  let doneA := phaseSpliceNewMode (K+1) (phaseSpliceNewMode 2 (1:Fin 2))
  let doneB := phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))
  let author := phaseSpliceTable A B doneA (phaseSpliceOldMode 4 (0:Fin 2))
  let authorDone := phaseSpliceNewMode (K+5) doneB
  let authorStart := phaseSpliceOldMode 6 (phaseSpliceOldMode 4 (0:Fin (K+1)))
  let retreat := texOriginalLateDirectTwoPaidBackToShortHigh (a:=TexActualSuccessShiftA p a) (b:=b)
  let head := phaseSpliceTable retreat author (2:Fin 3) authorStart
  let actualDone := phaseSpliceNewMode 3 authorDone
  let enter := texParentTwoStepBIngress (a:=TexActualSuccessShiftA p a) (b:=b)
  phaseSpliceTable head enter actualDone (0:Fin 3)

def texOriginalActualMovingFreshCapTable {p a b : Nat}
    (loB hiB : Fin b → Bool) (slotLow : Fin (TexActualSuccessShiftA p a) → Bool) :
    Table 16 (TexActualSuccessShiftA p a) b :=
  let retreat:=texOriginalLateDirectTwoPaidBackToShortHigh (a:=TexActualSuccessShiftA p a) (b:=b)
  let nav:=texSlotKNavTable 4 (fun w _ _=>texEpochSlotOneWindowCapPut w false) loB hiB
  let finish:=texOriginalDirectFinishFreshRecordHigh (b:=b) (fun w=>texEpochSlotOneWindowCapPut w true)
  let author:=phaseSpliceTable nav finish (4:Fin 5) (0:Fin 3)
  let first:=phaseSpliceTable retreat author (2:Fin 3) (phaseSpliceOldMode 3 (0:Fin 5))
  let rewind:=texOriginalWritebackParkedALeftTable (b:=b) slotLow
  let enter:=texParentTwoStepBIngress (a:=TexActualSuccessShiftA p a) (b:=b)
  let back:=phaseSpliceTable rewind enter (1:Fin 2) (0:Fin 3)
  phaseSpliceTable first back (phaseSpliceNewMode 3 (phaseSpliceNewMode 5 (2:Fin 3))) (0:Fin 5)

def texOriginalActualMovingReturnReadbackCount (K : Nat) : Nat := (3+(K+11)+3)+16+5
def texOriginalActualMovingReturnReadbackTable {K p a b k r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r)
    (loB hiB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool) :
    Table (texOriginalActualMovingReturnReadbackCount K) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let repaint:=texOriginalActualMovingRepaintTable (K:=K) h0 hN hw ha hA hp loB hiB
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let cap:=texOriginalActualMovingFreshCapTable loB hiB slotLow
  let first:=phaseSpliceTable repaint cap (phaseSpliceNewMode (3+(K+11)) (2:Fin 3)) (0:Fin 16)
  phaseSpliceTable first (texActualMovingReadbackAfterHeaderTableMaterial hp hd hh hr hg D)
    (phaseSpliceNewMode (3+(K+11)+3) (phaseSpliceNewMode 11 (phaseSpliceNewMode 2 (2:Fin 3)))) (0:Fin 5)

end TwoTapes.Physical.Preparation
