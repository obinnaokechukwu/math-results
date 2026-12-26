module
public import WindowTexOriginalActualFitStickyPrefix
public import WindowTexActualDetectorFitLaneMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texActualDetectorFitLaneTable {p hRaw b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (low high : Fin ((2*TexOriginalDirectDonorA p hRaw))→Bool)
    : Table 44 ((2*TexOriginalDirectDonorA p hRaw)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b) :=
  let seek:=texOriginalActualSavedLeftSeekRows (a:=(2*TexOriginalDirectDonorA p hRaw)) hg
  let restore:=phaseSpliceTable (texActualDetectorSignedCaptureTable (h:=hRaw) hp hd hh hr E lane hg false high)
    (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) low .left .stay false) (1:Fin 2) (0:Fin 2)
  let first:=phaseSpliceTable seek restore (1:Fin 2) (0:Fin 4)
  let rewind:=taggedSeekTable .b .reverse (fun _ : Fin ((2*TexOriginalDirectDonorA p hRaw))=>false)
    (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
  let second:=phaseSpliceTable first rewind (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 2)
  let clear:=texEpochClearSelectedStationaryGuideTable (a:=(2*TexOriginalDirectDonorA p hRaw)) (b:=TexActualDetectorRawB p b) D hg lane
  let inlet:=phaseSpliceTable second clear (phaseSpliceNewMode 6 (1:Fin 2)) (0:Fin 2)
  let valid:=fun w=>(texEpochIncomingSlotDatum hp E w lane).2
  let pair:=signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) low high .right .stay true false
  let two:=phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4)
  let prefixBank:=phaseSpliceTable (texOriginalWindowFitPrefixWalkRows (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) valid high)
    (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) low .left .stay false) (1:Fin 2) (0:Fin 2)
  let stamp:=texOriginalActualFitBoundaryRows (a:=(2*TexOriginalDirectDonorA p hRaw)) D hg lane
  let travelLow:=phaseSpliceTable two prefixBank (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin 4)
  let lower:=phaseSpliceTable travelLow stamp (phaseSpliceNewMode 8 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 2)
  let travelHigh:=phaseSpliceTable lower two (phaseSpliceNewMode 12 (1:Fin 2)) (0:Fin 8)
  let author:=phaseSpliceTable travelHigh stamp (phaseSpliceNewMode 14 (phaseSpliceNewMode 4 (3:Fin 4))) (0:Fin 2)
  let rewind2:=taggedSeekTable .b .reverse (fun _ : Fin ((2*TexOriginalDirectDonorA p hRaw))=>false) (texEpochRecordLeftRead hg)
  let boundary:=phaseSpliceTable author rewind2 (phaseSpliceNewMode 22 (1:Fin 2)) (0:Fin 2)
  let endpoint:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
  let logicalHead:=fun w=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane).2
  let wallRead:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
  let scan:=texOriginalActualFitLiteralRows (a:=(2*TexOriginalDirectDonorA p hRaw)) endpoint logicalHead wallRead
  let test:=phaseSpliceTable boundary scan (phaseSpliceNewMode 24 (1:Fin 2)) (0:Fin 8)
  phaseSpliceTable inlet test (phaseSpliceNewMode 8 (1:Fin 2)) 0

def texActualDetectorAllFitCount (k : Nat) : Nat := 90*(k-1+1)

def texActualDetectorAllFitFailStop (k : Nat) : Fin (texActualDetectorAllFitCount k) :=
  phaseSpliceNewMode (90*(k-1)) texOriginalActualFitFailed

def texActualDetectorAllFitPassStop (k : Nat) : Fin (texActualDetectorAllFitCount k) :=
  phaseSpliceNewMode (90*(k-1)) texOriginalActualFitPassed

/-- Literal finite all-lane fit test. The next physical lane
is always tested, even after a failure; only its local sticky
control track differs. No window data are changed. Both final
terminals are genuine fixed controller modes. -/
def texActualDetectorAllFitTable {p hRaw b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high : Fin ((2*TexOriginalDirectDonorA p hRaw))→Bool) :
    Table (texActualDetectorAllFitCount k) ((2*TexOriginalDirectDonorA p hRaw))
      (TexEpochRecordGuideSize r*TexActualDetectorRawB p b) :=
  texOriginalActualFitStickyPrefixTable
    (fun lane : Fin k=>texOriginalActualFitStickyLane (texActualDetectorFitLaneTable hp hd hh hr hg D E lane low high))
    (k-1) (by omega)

end TwoTapes.Physical.Preparation
