module
public import WindowTexOriginalDirectActualAFieldOrder
public import WindowTexOriginalDirectActualAViewRun
public import WindowTexOriginalSiblingCounterLowToBc
public import WindowTexFixedKSlotNavigationTable
public import WindowTexOriginalDirectActuallyClearsAndAuthorsRecordHigh
public import WindowTexOriginalWritebackActualBothHomes
public import WindowTexDirectSuffixActuallyReachesStationaryRecordLeft
public import WindowTexActualDirectSuffixThreePredicateLaneCycleMaterial
public import WindowTexOriginalDirectEndpointReservedATableMaterial
public import WindowTexOriginalFixedGuidePlaneOldRun
public import WindowTexOriginalFailedDirectSerialActualLaneRun
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexActualMirrorTerminalConsumeRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual initial bank, with the literal 2 mirror row modes,
15 physical record staging modes and 11k+1 actual lane serial modes.
The mode image of source-start 5 is a compile-time constant, not
a runtime geometry or branch callback. -/
def texActualCleanFirstDirectInitialStageBankMaterial {p h b k g d ar : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (kp : 0<k) (hg : 0<d) (gr : 0<TexEpochRecordGuideSize d)
    (F : TexSlotCounterLens (TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b) ar)
    (D : (Fin (k+1)→Bool)≃Fin d)
    (shortLoB shortHiB : Fin ar→Bool)
    (shortLo shortHi slotLo : Fin (2*TexChildHeaderAlphabet h)→Bool)
    (home headerLast : Fin (TexOriginalSharedFrameB p b)→Bool) :
    Table (2+(15+(11*k+1))) (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b) :=
  let old := stationarySlotOld (h:=TexOriginalDirectDonorA p h) (by decide : 0<2)
  let clear := fun w=>stationarySlotWord (0:Fin 2) (old w)
  let mark := fun w=>stationarySlotWord (1:Fin 2) (old w)
  let oldLow := fun w=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp w))
  let low := fun w=>oldLow (old w)
  let bHome := fun w=>home (stationarySlotOld gr w)
  let bLast := fun w=>headerLast (stationarySlotOld gr w)
  let seek := texOriginalSiblingCounterHighSeek (a:=2*TexOriginalDirectDonorA p h) F.hi
  let nav := texSlotKNavTable 4 (fun x _ _=>clear x) (fun w=>shortLoB (F.oldWord w)) (fun w=>shortHiB (F.oldWord w))
  let finish := texOriginalDirectFinishFreshRecordHigh (b:=TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b) mark
  let author := phaseSpliceTable nav finish (4:Fin 5) (0:Fin 3)
  let T := phaseSpliceTable seek author (1:Fin 2) (phaseSpliceOldMode 3 (0:Fin 5))
  let prepared := phaseSpliceNewMode 2 (phaseSpliceNewMode 5 (2:Fin 3))
  let rewind := texOriginalWritebackParkedALeftTable (b:=TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b) low
  let parent := texDirectSuffixStationaryInletTable (a:=2*TexOriginalDirectDonorA p h) bHome bLast
  let inlet := phaseSpliceTable rewind parent (1:Fin 2) (0:Fin 3)
  let S := phaseSpliceTable T inlet prepared (phaseSpliceOldMode 3 (0:Fin 2))
  let done := phaseSpliceNewMode 10 (phaseSpliceNewMode 2 (2:Fin 3))
  let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let lane := fun j : Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
    (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
    (fun x=>shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
    (fun x=>shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
    (fun x=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
    (texOriginalDirectEndpointSelectedStageTable hp hd hh hr E j) home headerLast
  let bank := texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane))
  let stageStart := texOriginalFailedDirectLaneImage (⟨0,kp⟩:Fin k) (5:Fin 11)
  let V := phaseSpliceTable S bank done stageStart
  let near:=texActualMirrorTerminalConsumeSeekMaterial (a:=2*TexOriginalDirectDonorA p h) (b:=TexOriginalSharedFrameB p b) D hg
  let startV:=phaseSpliceOldMode (11*k+1) (phaseSpliceOldMode 5 (phaseSpliceOldMode 8 (0:Fin 2)))
  phaseSpliceTable near V (1:Fin 2) startV

end TwoTapes.Physical.Preparation
