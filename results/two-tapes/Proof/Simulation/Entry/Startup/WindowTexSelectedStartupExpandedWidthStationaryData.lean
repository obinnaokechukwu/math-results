module
public import WindowTexSelectedStartupFin116StationaryData
public import WindowTexSelectedStartupFin146DeepFields
public import WindowTexSelectedPlacementWidthObserverRows
public import WindowTexFixedActualOriginalExpandedWidthTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected second count and copy/header suffix on the same
fixed Fin146. Every literal replacement preserves tagged lane data,
while the two rewinds and exit echo it. No historical B decoder alias. -/
theorem texSelectedStartupFin146DataRows {r a p b : Nat}
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let T:=texFixedActualOriginalRefinedFin146 hw hc ha hb hA hr hp hB hbody hret base
    let D:=texSelectedStartupStationaryData (b:=b) hp hbody hret
    ∀ q x y,D (T q x y).writeB=D y := by
  intro base T D
  let A:=fun _ : Fin (TexSelectedAllocatorFullA r a)=>(0:Fin 1)
  let aa:=UnitRulerB (ConsumedPackedB a)
  let bb:=TexFixedArithBase b
  let U:=texFixedActualSecondCountCodec hw hc ha hb hA hr hp hB hbody hret
  let second:=texFixedActualSecondRulerMachine hw hc ha hb hA hr hp hB hbody hret
  let P:=texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let raw:=packedUnaryCount aa bb hw hc (fun _=>false) (fun _=>false) (fun _=>false)
  let rawAB:=rulerDoubleTable (consumedPackedAB aa bb hw hc)
  let rawBA:=rulerSwapTable (rulerDoubleTable (consumedPackedBA aa bb hw hc))
  let ab:=texFixedSecondLiftBank P rawAB
  let ba:=texFixedSecondLiftBank P rawBA
  let shortLoA:=fun w=>rulerLowBit (unitRulerBits (P.readA w))
  let shortLoB:=fun w=>rulerLowBit (unitRulerBits (P.readB w))
  let lastB:=fun w : Fin (TexFixedArithFullB p b)=>(texChildHeaderPackedWriter hbody).last (unitRulerOld hret w)
  let dispatch:=texFixedActualOriginalSecondDispatcher hw hc ha hb hA hr hp hB hbody hret base
  let rawCopy:=unaryShortStageOnATable aa (UnitRulerB bb) hw (consumedInnerPositive bb hc)
  let copy:=texFixedSecondLiftBank P rawCopy
  let rewind:=unaryShortTwoRewindTable shortLoA shortLoB
  let exit:=unaryBHeaderExitTable (a:=TexSelectedAllocatorFullA r a) lastB
  let T140:=phaseSpliceWhenTable dispatch copy literalSecondCopyGate (0:Fin 2)
  let T144:=phaseSpliceTable T140 rewind (phaseSpliceNewMode 138 (1:Fin 2)) (0:Fin 4)
  have replace (w : Fin (TexFixedArithFullB p b)) (v : Fin (ConsumedPackedB bb)) : D (P.putB w v)=D w := by
    change D (texFixedSecondBReplace hb hp hB hbody hret w v)=D w
    unfold texFixedSecondBReplace
    exact (texPreparedChildReplaceRawBBankFields hB hp hbody hret w _).2.1
  have seed (w : Fin (TexFixedArithFullB p b)) : D (U.singleB w)=D w :=
    replace w (raw.singleB (P.readB w))
  have mark (w : Fin (TexFixedArithFullB p b)) (v : Bool) : D (U.putCount w v)=D w :=
    replace w (raw.putCount (P.readB w) v)
  have lifted {q : Nat} (bank : Table q (ConsumedPackedA aa) (ConsumedPackedB bb))
      (mode : Fin q) (x : Fin (TexSelectedAllocatorFullA r a)) (y : Fin (TexFixedArithFullB p b)) :
      D (texFixedSecondLiftBank P bank mode x y).writeB=D y := by
    let rr:=bank mode (P.readA x) (P.readB y)
    change D (if rr.writeB=P.readB y then y else P.putB y rr.writeB)=D y
    split
    · rfl
    · exact replace _ _
  have baseRows:=texSelectedStartupFin116DataRows ha hA hr hb hs hinner hp hB hbody hret
  have secondRows : ∀ q x y,A (second q x y).writeA=A x ∧ D (second q x y).writeB=D y :=
    texActualUnaryCountAdditionalObserverRowsMaterial U ab ba A D (fun _=>rfl) seed mark
      (fun q x y=>⟨rfl,lifted rawAB q x y⟩) (fun q x y=>⟨rfl,lifted rawBA q x y⟩)
  have dispatcherRows : ∀ q x y,A (dispatch q x y).writeA=A x ∧ D (dispatch q x y).writeB=D y :=
    texActualSecondDispatcherObserverRows base second U.singleB A D
      (fun q x y=>⟨rfl,baseRows q x y⟩) secondRows seed
  have row140:=phaseSpliceWhenObserverRows dispatch copy literalSecondCopyGate (0:Fin 2) A D dispatcherRows
    (fun q x y=>⟨rfl,lifted rawCopy q x y⟩)
  have row144:=phaseSpliceObserverRows T140 rewind (phaseSpliceNewMode 138 (1:Fin 2)) (0:Fin 4) A D
    row140 (unaryShortTwoRewindObserverRows shortLoA shortLoB A D)
  have rows : ∀ q x y,A (T q x y).writeA=A x ∧ D (T q x y).writeB=D y :=
    phaseSpliceObserverRows T144 exit (phaseSpliceNewMode 140 (3:Fin 4)) (0:Fin 2) A D
      row144 (unaryBHeaderExitObserverRows lastB A D)
  intro q x y
  exact (rows q x y).2

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual expanded width and placement/deposit/rewind assembly
also holds the separately observed stationary lane data. Exact width
A writes do not author B data. The B deposit replaces only its
selected second ruler word, preserving the tagged tuple. -/
theorem texSelectedStartupExpandedWidthDataRows {r a p b : Nat}
    (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (k : Nat) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let T:=texFixedActualOriginalExpandedWidthTableMaterial hN hc hw ha hb hA hr hp hs hinner hB hbody hret base k
    let D:=texSelectedStartupStationaryData (b:=b) hp hbody hret
    ∀ q x y,D (T q x y).writeB=D y := by
  intro base T D
  let A:=fun _ : Fin (TexSelectedAllocatorFullA r a)=>(0:Fin 1)
  let aa:=UnitRulerB (ConsumedPackedB a)
  let bb:=TexFixedArithBase b
  let old:=texFixedActualOriginalRefinedFin146 hw hc ha hb hA hr hp hB hbody hret base
  let P:=texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let shortLoA:=fun w=>rulerLowBit (unitRulerBits (P.readA w))
  let place:=texFixedActualExpandedPlacementBankMaterial (b:=bb) (p:=p) ha hA hr k
  let placed:=texFixedActualExpandedPlacementTableMaterial ha hA hr k old
  let depRaw:=rulerSingleCopyTable (packedRulerDouble aa (UnitRulerB bb) hw (consumedInnerPositive bb hc))
  let dep:=texFixedSecondLiftBank P depRaw
  let stop:=phaseSpliceNewMode 146 (⟨18+4*(k+1)-1,by omega⟩ : Fin (18+4*(k+1)))
  let J:=phaseSpliceTable placed dep stop (0:Fin 2)
  let rewind:=signedRulerDriveTable (b:=TexFixedArithFullB p b) shortLoA .left .stay false
  let expanded:=texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hc ha hb hA hr hp hB hbody hret old k
  let S:=texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
  let width:=texFixedActualPreparedWidthRoundTripBankMaterial hN hw ha hA hr S
  have oldRows:=texSelectedStartupFin146DataRows hw ha hA hr hc hb hs hinner hp hB hbody hret
  have placeRows : ∀ q x y,A (place q x y).writeA=A x ∧ D (place q x y).writeB=D y :=
    texActualExpandedPlacementPrimitiveObserverRows k _ _ _ _ A D
  have before:=phaseSpliceObserverRows old place (phaseSpliceNewMode 144 (1:Fin 2)) (⟨0,by omega⟩:Fin (18+4*(k+1))) A D
    (fun q x y=>⟨rfl,oldRows q x y⟩) placeRows
  have depRows : ∀ q x y,A (dep q x y).writeA=A x ∧ D (dep q x y).writeB=D y := by
    intro q x y
    let rr:=depRaw q (P.readA x) (P.readB y)
    refine ⟨rfl,?_⟩
    change D (if rr.writeB=P.readB y then y else P.putB y rr.writeB)=D y
    split
    · rfl
    · change D (texFixedSecondBReplace hb hp hB hbody hret y rr.writeB)=D y
      unfold texFixedSecondBReplace
      exact (texPreparedChildReplaceRawBBankFields hB hp hbody hret y _).2.1
  have after:=phaseSpliceObserverRows placed dep stop (0:Fin 2) A D before depRows
  have expandedRows : ∀ q x y,A (expanded q x y).writeA=A x ∧ D (expanded q x y).writeB=D y :=
    phaseSpliceObserverRows J rewind (phaseSpliceNewMode (146+(18+4*(k+1))) (1:Fin 2)) (0:Fin 2) A D after
      (signedRulerDriveObserverRows shortLoA .left .stay false A D)
  have widthRows : ∀ q x y,A (width q x y).writeA=A x ∧ D (width q x y).writeB=D y :=
    phaseSpliceObserverRows _ _ (3:Fin 4) (0:Fin 4) A D
      (texOriginalWidthStageObserverRows _ _ _ A D (fun _ _ _=>rfl))
      (unaryShortTwoRewindObserverRows _ _ A D)
  have rows : ∀ q x y,A (T q x y).writeA=A x ∧ D (T q x y).writeB=D y :=
    texOriginalRepeatableWidthInterposeObserverRows expanded width ⟨114,by omega⟩
      (phaseSpliceOldMode 4 (0:Fin 4)) (phaseSpliceNewMode 4 (3:Fin 4)) A D expandedRows widthRows
  intro q x y
  exact (rows q x y).2

end TwoTapes.Physical.Preparation
