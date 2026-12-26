module
public import WindowTexOriginalActualEmittedWriteTailMeasured
public import WindowTexActualRetainedWholeFieldsMaterial
public import WindowTexOriginalActualRetainedEdgeConsumes
public import WindowTexOriginalActualRetainedFindsWFromEdge
public import WindowTexOriginalActualStationaryEdgeAuthor
public import WindowTexOriginalResumeNextSlotLowFromActualPaintedFrame
public import WindowTexOriginalActualShiftFindsActiveStageInlet
public import WindowTexWindowTemplateAdvance
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One selected signed physical writeback lane after the actual
sign read. Sign is fixed in this local copy of the bank, never
supplied by a recursive return. Emitted valid prefixes stream
with their true runtime stop flag; then actual retained W is
staged and written, temporary stationary edge is erased, and
both heads return to A1/W-high. -/
def texActualMovingWritebackLaneBranchTableMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool) :
    Table 51 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
  let origin:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
  let shortHigh:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let flag:=texEpochSlotOneWindowCap (p:=p) (a:=a)
  let windowLeft:=texEpochRecordLeftRead (b:=TexOriginalSharedFrameB p b) hg
  let trailing:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
  let edge:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
  let seekW:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
  let crossL:=texOriginalActualRetainedLeaveLocalWLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
  let crossR:=texOriginalActualRetainedLeaveStationaryEdge (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
  let seekTrail:=taggedSeekTable .b .forward (fun _ : Fin (TexActualSuccessShiftA p a)=>false) trailing
  let p4:=phaseSpliceTable seekW crossL (1:Fin 2) (0:Fin 2)
  let p6:=phaseSpliceTable p4 seekW (3:Fin 4) 0
  let p8:=phaseSpliceTable p6 seekTrail (5:Fin 6) 0
  let p11:=phaseSpliceTable p8 (texOriginalResumeNextSlotLowTable low) (7:Fin 8) (0:Fin 3)
  let cycle:=texOriginalActualEmittedWriteTailTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr (texEpochRecordGuidePos hg) E lane (texWindowTemplateBMotion reverse) low shortHigh
  let emit:=texOriginalActualEmittedGateTable cycle texOriginalActualEmittedWriteTailDone flag
  let stamp:=texOriginalActualStationaryEdgeTable (a:=TexActualSuccessShiftA p a) D hg true
  let homeA:=taggedSeekTable .a .reverse origin (fun _ : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>false)
  let seekWL:=taggedSeekTable .b .forward (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
  let findW:=phaseSpliceTable (phaseSpliceTable homeA crossR (1:Fin 2) (0:Fin 2)) seekWL (3:Fin 4) (0:Fin 2)
  let capture:=texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg false texEpochSlotOneWindowCap
  let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) origin .left .stay false
  let prepare:=phaseSpliceTable capture rewind (1:Fin 2) (0:Fin 2)
  let findEdge:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) edge
  let returnBank:=phaseSpliceTable (phaseSpliceTable seekW crossL (1:Fin 2) (0:Fin 2)) findEdge (3:Fin 4) (0:Fin 2)
  let prepReturn:=phaseSpliceTable prepare returnBank (3:Fin 4) (0:Fin 6)
  let deposit:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg reverse
  let retained:=phaseSpliceTable prepReturn deposit (9:Fin 10) (0:Fin 2)
  let consume:=phaseSpliceTable (texOriginalActualRetainedEdgeRewindTable (a:=TexActualSuccessShiftA p a) edge reverse)
    (texOriginalActualStationaryEdgeTable (a:=TexActualSuccessShiftA p a) D hg false) (1:Fin 2) (0:Fin 2)
  let wallSeek:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) edge
  let p19:=phaseSpliceTable p11 emit (10:Fin 11) (0:Fin 8)
  let p21:=phaseSpliceTable p19 stamp (12:Fin 19) (0:Fin 2)
  let p27:=phaseSpliceTable p21 findW (20:Fin 21) (0:Fin 6)
  let p39:=phaseSpliceTable p27 retained (26:Fin 27) (0:Fin 12)
  let p43:=phaseSpliceTable p39 consume (38:Fin 39) (0:Fin 4)
  let p49:=phaseSpliceTable p43 findW (42:Fin 43) (0:Fin 6)
  phaseSpliceTable p49 wallSeek (48:Fin 49) 0

def texActualMovingWritebackLaneBranchStopMaterial : Fin 51 := 50

end TwoTapes.Physical.Preparation
