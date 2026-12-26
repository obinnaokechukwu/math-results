module
public import WindowTexSelectedStartupExpandedWidthStationaryData
public import WindowTexSelectedStartupArithmeticAllocatorStationaryData
public import WindowTexActualSelectedFullStartupOuterAtRightCornerWithVisitsAndNavTiles
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact selected original q0/width/placement/arithmetic/allocator
raw controller preserves the stationary lane tuple at every row. -/
theorem texSelectedFullStartupRawDataRows {r a p b : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (k K : Nat) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let T:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let D:=texSelectedStartupStationaryData (b:=b) hp hbody hret
    ∀ q x y,D (T q x y).writeB=D y := by
  intro base T D
  let A:=fun _ : Fin (TexSelectedAllocatorFullA r a)=>(0:Fin 1)
  let W:=texFixedActualOriginalExpandedWidthTableMaterial hN hc hw ha hb hA hr hp hs hinner hB hbody hret base k
  let arith:=texActualSelectedConcreteArithmeticBank hw ha hA hr h0 hc hb hp hB hbody hret
  let P:=texActualSelectedExpandedArithmeticTable hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k
  let N:=146+(18+4*(k+1))+2+2+1+8
  let alloc:=texActualSelectedAllocatorCyclicBank ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K
  have widthRows:=texSelectedStartupExpandedWidthDataRows hN hw ha hA hr hc hb hs hinner hp hB hbody hret k
  have arithRows:=texSelectedStartupArithDataRows hw ha hA hr h0 hc hb hp hB hbody hret
  have allocRows:=texSelectedStartupAllocatorDataRows ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K
  have before : ∀ q x y,A (P q x y).writeA=A x ∧ D (P q x y).writeB=D y :=
    phaseSpliceObserverRows W arith ⟨146+(18+4*(k+1))+2+1,by omega⟩ (0:Fin 8) A D
      (fun q x y=>⟨rfl,widthRows q x y⟩) (fun q x y=>⟨rfl,arithRows q x y⟩)
  have rows : ∀ q x y,A (T q x y).writeA=A x ∧ D (T q x y).writeB=D y :=
    phaseSpliceObserverRows P alloc (phaseSpliceNewMode N (7:Fin 8)) (texFrameSlotsCounterMode K (0:Fin 2) (0:Fin 6))
      A D before (fun q x y=>⟨rfl,allocRows q x y⟩)
  intro q x y
  exact (rows q x y).2

/-- Current literal outer startup and A-home/right-corner bank
preserves actual stationary lane data at every physical prefix.
This conclusion is on the same J as native 327. No claim about
the mutable outer guide plane is needed or made here. -/
theorem texSelectedFullStartupOuterCornerDataEveryPrefix {r a p b g : Nat} (hg : 0<g)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (k K : Nat)
    (c : Configuration (texActualSelectedFullStartupRawModeCount k K+(2+3))
      (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (t : Nat) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let T:=texActualSelectedFullStartupOuterTable hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let home:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>
      texSelectedAllocatorRawOrigin ha0 (texSelectedAllocatorNavRead hN hw ha hA hr (stationarySlotOld (by decide : 0<2) w))
    let high:=fun w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (stationarySlotOld (texEpochRecordGuidePos hg) w)))
    let J:=phaseSpliceTable T (texActualSelectedAHomeRightCornerBank home high) (texActualSelectedFullStartupRawStop k K) (0:Fin (2+3))
    let D:=fun w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>
      texSelectedStartupStationaryData (b:=b) hp hbody hret (stationarySlotOld (texEpochRecordGuidePos hg) w)
    ∀ z,D ((run J c t).tapeB z)=D (c.tapeB z) := by
  intro base T home high J D
  let Raw:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
  let A:=fun _ : Fin (2*TexSelectedAllocatorFullA r a)=>(0:Fin 1)
  let DD:=texSelectedStartupStationaryData (b:=b) hp hbody hret
  have raw:=texSelectedFullStartupRawDataRows ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret k K
  have liftRows : ∀ q x y,A (T q x y).writeA=A x ∧ D (T q x y).writeB=D y := by
    intro q x y
    let x0:=stationarySlotOld (by decide : 0<2) x
    let y0:=stationarySlotOld (texEpochRecordGuidePos hg) y
    let row:=Raw q x0 y0
    refine ⟨rfl,?_⟩
    change DD (stationarySlotOld (texEpochRecordGuidePos hg)
      (stationarySlotWord (stationarySlotPayload (texEpochRecordGuidePos hg) y) row.writeB))=DD y0
    rw [stationarySlotOld_word]
    exact raw q x0 y0
  have homeRow : ∀ q x y,A (texRefinedTrackedOriginalAHomeTable home q x y).writeA=A x ∧
      D (texRefinedTrackedOriginalAHomeTable home q x y).writeB=D y := by
    intro q x y
    unfold texRefinedTrackedOriginalAHomeTable taggedSeekTable
    split
    · split
      · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have cornerRow : ∀ q x y,A (texRefinedActualPostAllocatorRightCornerTable high q x y).writeA=A x ∧
      D (texRefinedActualPostAllocatorRightCornerTable high q x y).writeB=D y := by
    intro q x y
    unfold texRefinedActualPostAllocatorRightCornerTable
    split
    · exact ⟨rfl,rfl⟩
    · split
      · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
  have suffixRows : ∀ q x y,A (texActualSelectedAHomeRightCornerBank home high q x y).writeA=A x ∧
      D (texActualSelectedAHomeRightCornerBank home high q x y).writeB=D y :=
    phaseSpliceObserverRows _ _ (1:Fin 2) (0:Fin 3) A D homeRow cornerRow
  have rows : ∀ q x y,A (J q x y).writeA=A x ∧ D (J q x y).writeB=D y :=
    phaseSpliceObserverRows T _ (texActualSelectedFullStartupRawStop k K) (0:Fin (2+3)) A D liftRows suffixRows
  exact (texActualObserverRowsEveryPrefixMaterial J A D rows c t).2

end TwoTapes.Physical.Preparation
