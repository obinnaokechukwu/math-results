module
public import WindowTexOriginalLateDirectActualZeroChoiceAtShortHigh
public import WindowTexOriginalLateDirectHeaderBackThroughParentEdge
public import WindowTexOriginalCallerSkipSplice
public import WindowTexOriginalActualCarrierLateDirectReadback
public import WindowTexOriginalLateDirectWritebackPhysicalAView
public import WindowTexOriginalFailedDirectSerialActualLaneRun
public import WindowTexOriginalSharedRetainedWriteMeasured

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- These are the literal remaining range1 banks: exactly 15/3/17/15
and 11k+1 modes. Original compact skip at Bc-1 is a paid row; the
actual three-predicate stationary lane uses distinct short and whole
slot guides. All parameters are chosen physical finite selectors,
not current measured locations or exponent. -/
structure TexActualLateCodeThreeBanksMaterial (k a b:Nat) where
  prepared:Table 15 a b
  choose:Table 3 a b
  positive:Table 17 a b
  zero:Table 15 a b
  writer:Table (11*k+1) a b

def texActualLateCodeThreeBanksMaterial {p h b r k g:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (gr:0<r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (low high:Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (put clear mark:Fin (2*TexOriginalDirectDonorA p h)→Fin (2*TexOriginalDirectDonorA p h))
    (shortLow shortHigh childFirst childLast parentHome parentLast:Fin (r*TexOriginalSharedFrameB p b)→Bool)
    (slotShortLo slotShortHi slotLow:Fin (2*(2*TexChildHeaderAlphabet h))→Bool)
    (oldHome:Fin (UnitRulerB b)→Bool) (oldHeaderLast:Fin (TexOriginalSharedFrameB p b)→Bool) :
    TexActualLateCodeThreeBanksMaterial k (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b) :=
  let wipe:=texReturnedSlotClearTable high put
  let rewind:=texOriginalWritebackParkedALeftTable low
  let reset:=phaseSpliceTable wipe rewind (1:Fin 2) (0:Fin 2)
  let back:=phaseSpliceTable reset texOriginalLateDirectTwoPaidBackToShortHigh
    (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 3)
  let nav:=texSlotKNavTable 4 (fun x _ _=>clear x) shortLow shortHigh
  let write:=texOriginalDirectFinishFreshRecordHigh mark
  let author:=phaseSpliceTable nav write (4:Fin 5) (0:Fin 3)
  let prepared:=phaseSpliceTable back author (phaseSpliceNewMode 4 (2:Fin 3)) (phaseSpliceOldMode 3 (0:Fin 5))
  let inward:=phaseSpliceTable rewind texParentTwoStepBIngress (1:Fin 2) (0:Fin 3)
  let toRecord:=phaseSpliceTable inward (unaryBHeaderExitTable childLast) (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin 2)
  let copy:=texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable
    (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp)
    (texOriginalLateDirectReadbackTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr))
  let couple:=texOriginalLateDirectCoupledRewind low
  let childBack:=texOriginalLateDirectChildHeaderBack childFirst
  let edge:=phaseSpliceTable couple childBack (1:Fin 2) (0:Fin 3)
  let parent:=texDirectSuffixStationaryInletTable parentHome parentLast
  let parentInlet:=texOriginalCallerSkipSplice edge parent (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin 3)
  let zeroParentInlet:=texOriginalCallerSkipSplice edge parent (phaseSpliceNewMode 2 (1:Fin 3)) (0:Fin 3)
  let positiveCopy:=phaseSpliceTable toRecord copy (phaseSpliceNewMode 5 (1:Fin 2)) (0:Fin 2)
  let zeroCopy:=phaseSpliceTable inward copy (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin 2)
  let positive:=phaseSpliceTable positiveCopy parentInlet (phaseSpliceNewMode 7 (1:Fin 2))
    (phaseSpliceOldMode 3 (phaseSpliceOldMode 3 (0:Fin 2)))
  let zero:=phaseSpliceTable zeroCopy zeroParentInlet (phaseSpliceNewMode 5 (1:Fin 2))
    (phaseSpliceOldMode 3 (phaseSpliceOldMode 3 (0:Fin 2)))
  let home:=fun w:Fin (TexOriginalSharedFrameB p b)=>oldHome
    (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))))
  let lane:=fun j:Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
    (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
    (fun x=>slotShortLo (stationaryTaggedSlotOld hp x)) (fun x=>slotShortHi (stationaryTaggedSlotOld hp x))
    (fun x=>slotLow (stationaryTaggedSlotOld hp x))
    (texOriginalSharedRetainedWriteTable (h:=2*(2*TexChildHeaderAlphabet h)) hp hd hh hr E j .right) home oldHeaderLast
  let writer:=texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable
    (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp) (texOriginalFailedDirectSerialTable lane))
  ⟨prepared,texOriginalLateDirectZeroChoice shortLow,positive,zero,writer⟩

end TwoTapes.Physical.Preparation
