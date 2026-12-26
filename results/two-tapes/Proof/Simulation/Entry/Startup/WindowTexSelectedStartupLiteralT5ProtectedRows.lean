module
public import WindowTexSelectedStartupDeepCountFields
public import WindowTexPreparedInnerShortCopyFields
public import WindowUnaryLiteralT5FirstCorrectedExitFromAuthoredQ50
import all WindowUnaryLiteralPackedShortCycleFromQ50
public import WindowTexFixedActualSecondRulerStaticObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The selected literal short-shelf author changes only short
live/first/last underneath the stripe, retaining the actual deeper
word and independent tagged recordEnd. -/
theorem texSelectedStartupShortShelfDeepFields {p b : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (y : Fin (TexFixedArithFullB p b)) (live first last : Bool) :
    let next:=texPreparedChildPutInnerShortShelf hb hs hinner hB hp hbody hret y live first last
    texSelectedStartupDeepB h0 hc hb hp hB hbody hret next=
      texSelectedStartupDeepB h0 hc hb hp hB hbody hret y ∧
    stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret next))=
      stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret y)) := by
  intro next
  have shelf:= (texPreparedChildPutInnerShortShelfFields hb hs hinner hB hp hbody hret y live first last).1
  let old:=unitRulerOld hs (consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret y))
  have read : unaryShortShelfOld hb (unitRulerOld hs
      (consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret next)))=unaryShortShelfOld hb old :=
    (congrArg (unaryShortShelfOld hb) shelf).trans (unaryShortShelfStampFields hb old live first last).1
  refine ⟨congrArg (fun v=>stationarySlotOld (by decide : 0<2)
    (consumedPackedKeepB h0 (consumedPackedKeepB hc v))) read,?_⟩
  unfold next texPreparedChildPutInnerShortShelf
  exact (texPreparedChildReplaceRawBBankFields hB hp hbody hret y _).2.2.1

/-- Every actual fixed short-copy, sparse half and saturated trim row,
including singleton terminal clear, is either an echo or the literal
selected count/short writer. This is a row theorem on the actual
Fin116 controller; no assumed valid future chart enters it. -/
theorem texActualLiteralT5ObserverRows {a b pa pb p X Y : Nat}
    {U : UnaryCountCodec a b pa pb} (S : LiteralShortCopyFields (p:=p) U)
    (old : Table 29 a b) (A : Fin a→Fin X) (B : Fin b→Fin Y)
    (oldRows : ∀ q x y,A (old q x y).writeA=A x ∧ B (old q x y).writeB=B y)
    (markB : ∀ y v,B (U.putCount y v)=B y)
    (shortB : ∀ y live first last,B (S.put y live first last)=B y) :
    let bank:=literalScaleCycleTable S
    let T:=unaryBReturnShortTable old (literalShortCopyInstall (literalShortCopyTable S) (literalShortCycleSuffix bank))
    ∀ q x y,A (literalFinalQ100Table T (literalExtraTrimTable S) q x y).writeA=A x ∧
      B (literalFinalQ100Table T (literalExtraTrimTable S) q x y).writeB=B y := by
  intro bank T
  have shortRows : ∀ q x y,A (literalShortCopyTable S q x y).writeA=A x ∧
      B (literalShortCopyTable S q x y).writeB=B y :=
    texActualUnaryCountAdditionalObserverRowsMaterial (literalShortCopyCodec S)
      literalShortCopyDormant literalShortCopyDormant A B
      (fun _=>rfl) (fun _=>rfl) (fun y v=>shortB y (!v) _ _)
      (fun _ _ _=>⟨rfl,rfl⟩) (fun _ _ _=>⟨rfl,rfl⟩)
  have halfRows : ∀ q x y,A (unaryHalfTable U q x y).writeA=A x ∧
      B (unaryHalfTable U q x y).writeB=B y := by
    intro q x y
    unfold unaryHalfTable
    dsimp only
    split
    · split
      · split
        · exact ⟨rfl,markB _ _⟩
        · exact ⟨rfl,markB _ _⟩
      · exact ⟨rfl,rfl⟩
    · split
      · split
        · split
          · exact ⟨rfl,rfl⟩
          · exact ⟨rfl,rfl⟩
        · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
  have trimRows : ∀ q x y,A (literalMeasuredShortTrimTable S q x y).writeA=A x ∧
      B (literalMeasuredShortTrimTable S q x y).writeB=B y := by
    intro q x y
    unfold literalMeasuredShortTrimTable
    split
    · split
      · exact ⟨rfl,shortB _ _ _ _⟩
      · exact ⟨rfl,rfl⟩
    · split
      · exact ⟨rfl,shortB _ _ _ _⟩
      · split
        · split
          · exact ⟨rfl,rfl⟩
          · exact ⟨rfl,rfl⟩
        · exact ⟨rfl,rfl⟩
  have cycleRows : ∀ q x y,A (bank q x y).writeA=A x ∧ B (bank q x y).writeB=B y := by
    intro q x y
    unfold bank literalScaleCycleTable
    split
    · exact halfRows _ _ _
    · split
      · exact trimRows _ _ _
      · exact ⟨rfl,rfl⟩
  let suffix:=literalShortCopyInstall (literalShortCopyTable S) (literalShortCycleSuffix bank)
  have suffixRows : ∀ q x y,A (suffix q x y).writeA=A x ∧ B (suffix q x y).writeB=B y := by
    intro q x y
    unfold suffix literalShortCopyInstall
    split
    · exact shortRows _ _ _
    · unfold literalShortCycleSuffix
      split
      · exact cycleRows _ _ _
      · exact ⟨rfl,rfl⟩
  have tRows : ∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y := by
    intro q x y
    unfold T unaryBReturnShortTable
    split
    · exact ⟨rfl,rfl⟩
    · split
      · exact oldRows _ _ _
      · exact suffixRows _ _ _
  have extraRows : ∀ q x y,A (literalExtraTrimTable S q x y).writeA=A x ∧
      B (literalExtraTrimTable S q x y).writeB=B y := by
    intro q x y
    unfold literalExtraTrimTable
    split
    · dsimp only
      split
      · exact ⟨rfl,shortB _ _ _ _⟩
      · exact trimRows _ _ _
    · exact ⟨rfl,rfl⟩
  intro q x y
  unfold literalFinalQ100Table
  split
  · exact ⟨rfl,rfl⟩
  · split
    · exact tRows _ _ _
    · exact extraRows _ _ _

end TwoTapes.Physical.Preparation
