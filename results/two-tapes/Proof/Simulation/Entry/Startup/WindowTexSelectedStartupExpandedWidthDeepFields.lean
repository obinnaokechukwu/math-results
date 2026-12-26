module
public import WindowTexSelectedStartupFin146DeepFields
public import WindowTexSelectedPlacementWidthObserverRows
public import WindowTexFixedActualOriginalExpandedWidthTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual width round trip, original Fin146 prefix, placement,
B deposit and rewind all preserve only the true deepest physical
record and independent record-end. Mutable navigation is not frozen. -/
theorem texSelectedStartupExpandedWidthDeepEveryPrefix {r a p b : Nat}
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
    (k : Nat) (c : Configuration (146+(18+4*(k+1))+2+2+1+8) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (t : Nat) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let T:=texFixedActualOriginalExpandedWidthTableMaterial hN hc hw ha hb hA hr hp hs hinner hB hbody hret base k
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
    (∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y) ∧
    (∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y) ∧
    (∀ z,A ((run T c t).tapeA z)=A (c.tapeA z)) ∧
    (∀ z,B ((run T c t).tapeB z)=B (c.tapeB z)) ∧
    (∀ z,E ((run T c t).tapeB z)=E (c.tapeB z)) := by
  intro base T A B E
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
  obtain ⟨oldRows,oldEnd,_,_,_⟩ := texSelectedStartupFin146DeepEveryPrefix ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret
    (phaseSpliceView (0:Fin 146) c) 0
  have placeRows {Y : Nat} (O : Fin (TexFixedArithFullB p b)→Fin Y) :
      ∀ q x y,A (place q x y).writeA=A x ∧ O (place q x y).writeB=O y :=
    texActualExpandedPlacementPrimitiveObserverRows k _ _ _ _ A O
  have depRows : ∀ q x y,A (dep q x y).writeA=A x ∧ B (dep q x y).writeB=B y ∧
      E (dep q x y).writeB=E y := by
    intro q x y
    let row:=depRaw q (P.readA x) (P.readB y)
    have raw:=rulerSingleCopyProtectedRows (packedRulerDouble aa (UnitRulerB bb) hw (consumedInnerPositive bb hc))
      q (P.readA x) (P.readB y)
    have rawA : row.writeA=P.readA x := raw.1
    have rawB : consumedPackedKeepB hc row.writeB=consumedPackedKeepB hc (P.readB y) :=
      (consumedPackedABFactors hw hc _ _ raw.2).1
    constructor
    · change A (if row.writeA=P.readA x then x else P.putA x row.writeA)=A x
      rw [ite_eq_left rawA]
    · change B (if row.writeB=P.readB y then y else P.putB y row.writeB)=B y ∧
        E (if row.writeB=P.readB y then y else P.putB y row.writeB)=E y
      split
      · exact ⟨rfl,rfl⟩
      · constructor
        · have h:=texFixedSecondBReplaceRead hb hp hB hbody hret y row.writeB
          have kept:=(congrArg (consumedPackedKeepB hc) h).trans rawB
          exact congrArg (fun v=>stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 v)) kept
        · change E (texFixedSecondBReplace hb hp hB hbody hret y row.writeB)=E y
          unfold texFixedSecondBReplace
          exact (texPreparedChildReplaceRawBBankFields hB hp hbody hret y _).2.2.1
  have expandedRows {Y : Nat} (O : Fin (TexFixedArithFullB p b)→Fin Y)
      (prior : ∀ q x y,A (old q x y).writeA=A x ∧ O (old q x y).writeB=O y)
      (deposited : ∀ q x y,A (dep q x y).writeA=A x ∧ O (dep q x y).writeB=O y) :
      ∀ q x y,A (expanded q x y).writeA=A x ∧ O (expanded q x y).writeB=O y := by
    have first:=phaseSpliceObserverRows old place (phaseSpliceNewMode 144 (1:Fin 2)) (⟨0,by omega⟩:Fin (18+4*(k+1))) A O prior (placeRows O)
    have after:=phaseSpliceObserverRows placed dep stop (0:Fin 2) A O first deposited
    exact phaseSpliceObserverRows J rewind (phaseSpliceNewMode (146+(18+4*(k+1))) (1:Fin 2)) (0:Fin 2) A O after
      (signedRulerDriveObserverRows shortLoA .left .stay false A O)
  have widthPut (w : Fin (TexSelectedAllocatorFullA r a)) (lo hi : Bool) :
      A (texFixedActualOriginalWidthStagePut hN hw ha hA hr w lo hi)=A w := by
    have h:=(texFixedActualOriginalWidthStageReadback hN hw ha hA hr w lo hi).1
    have keep:=(congrArg (unitRulerOld hN) h).trans
      (texOriginalWidthStagePutFields hN (texFixedActualOriginalWidthRead hw ha hA hr w) lo hi).1
    exact congrArg (consumedPackedKeepB ha0) keep
  have widthRows {Y : Nat} (O : Fin (TexFixedArithFullB p b)→Fin Y) :
      ∀ q x y,A (width q x y).writeA=A x ∧ O (width q x y).writeB=O y := by
    exact phaseSpliceObserverRows _ _ (3:Fin 4) (0:Fin 4) A O
      (texOriginalWidthStageObserverRows _ _ _ A O widthPut)
      (unaryShortTwoRewindObserverRows _ _ A O)
  have deepRows : ∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y :=
    texOriginalRepeatableWidthInterposeObserverRows expanded width ⟨114,by omega⟩
      (phaseSpliceOldMode 4 (0:Fin 4)) (phaseSpliceNewMode 4 (3:Fin 4)) A B
      (expandedRows B oldRows (fun q x y=>⟨(depRows q x y).1,(depRows q x y).2.1⟩))
      (widthRows B)
  have endRows : ∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y :=
    texOriginalRepeatableWidthInterposeObserverRows expanded width ⟨114,by omega⟩
      (phaseSpliceOldMode 4 (0:Fin 4)) (phaseSpliceNewMode 4 (3:Fin 4)) A E
      (expandedRows E oldEnd (fun q x y=>⟨(depRows q x y).1,(depRows q x y).2.2⟩))
      (widthRows E)
  have actual:=texActualObserverRowsEveryPrefixMaterial T A B deepRows c t
  have ends:=texActualObserverRowsEveryPrefixMaterial T A E endRows c t
  exact ⟨deepRows,endRows,actual.1,actual.2,ends.2⟩

end TwoTapes.Physical.Preparation
