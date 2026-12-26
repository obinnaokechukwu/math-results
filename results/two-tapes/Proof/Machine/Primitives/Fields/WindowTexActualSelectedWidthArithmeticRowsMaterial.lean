module
public import WindowTexFixedArithBReserve
public import WindowTexOriginalArithmeticWidthReverseDepositRows
public import WindowTexPreparedLiftSixBank

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine fixed arithmetic writer on the selected new width carrier.
This separately named row module extracts the literal original writer
and reverse motion; no historical 175/179-state equality is claimed. -/
def texActualSelectedArithAuthorWord {b p : Nat} (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) (lo hi : Bool) : Fin (TexFixedArithFullB p b) :=
  texFixedArithBReplace hc hb hp hB hbody hret w
    (texSmallFourSlotAuthorWord h0 (texFixedArithBRead hc hb hp hB hbody hret w) lo hi)

theorem texActualSelectedArithAuthorWordFields {b p : Nat} (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) (lo hi : Bool) :
    let F := texFixedActualArithAllocatorLens h0 hc hb hp hB hbody hret
    let z := texActualSelectedArithAuthorWord h0 hc hb hp hB hbody hret w lo hi
    F.oldWord z=F.oldWord w ∧ F.digit z=false ∧ F.lo z=lo ∧ F.hi z=hi := by
  intro F z
  let P := texFixedArithBRead hc hb hp hB hbody hret
  let next := texSmallFourSlotAuthorWord h0 (P w) lo hi
  let raw := texDedicatedSlotCounterLens h0
  obtain ⟨read,ruler,_,_,_,_⟩ :=
    texFixedArithBReplaceReadAndHoldsRuler hc hb hp hB hbody hret w next
  obtain ⟨orig,clear,low,high⟩ := texSmallFourSlotAuthorWordFields h0 (P w) lo hi
  have exactRead : P z=next := read
  have exactPair : unitRulerBits (texFixedSecondBRead hb hp hB hbody hret z)=
      unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w) := ruler
  refine ⟨?_,?_,?_,?_⟩
  · change stationarySlotWord
      (stationarySlotPayload (by decide : 0<2) (raw.oldWord (P z)))
      (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret z))=
      stationarySlotWord (stationarySlotPayload (by decide : 0<2) (raw.oldWord (P w)))
      (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w))
    rw [exactRead,orig,exactPair]
  · change raw.digit (P z)=false
    rw [exactRead]; exact clear
  · change raw.lo (P z)=lo
    rw [exactRead]; exact low
  · change raw.hi (P z)=hi
    rw [exactRead]; exact high

/-- Ordinary late deposit: both heads move left unless the actual
authored A low bit is set. B marks/counter digits use the real
once-allocated arithmetic lane and the existing short ruler is not
modified. -/
def texActualSelectedArithReverseRows {a b : Nat} (low high : Fin a → Bool)
    (putWord : Fin b → Bool → Bool → Fin b) : Table 2 a b := fun q x y =>
  if q=0 then
    let lo := low x
    let hi := high x
    let motion := if lo then Motion.stay else .left
    ⟨if lo then 1 else 0,x,putWord y lo hi,motion,motion⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texActualSelectedArithReverseAgreesOriginal {a b : Nat} (hb : 0<b) :
    texActualSelectedArithReverseRows (a:=UnitRulerB a) (fun w => rulerLowBit (unitRulerBits w))
      (fun w => rulerHighBit (unitRulerBits w)) (texSmallFourSlotAuthorWord hb)=
      texOriginalArithmeticWidthReverseDepositTable hb := rfl


def texActualSelectedArithSmallRows {a b : Nat}
    (putWord : Fin b → Bool → Bool → Fin b) : Table 3 a b :=
  fun q x y =>
    if q=0 then ⟨1,x,putWord y false true,.stay,.left⟩
    else if q=1 then ⟨2,x,putWord y true false,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texActualSelectedArithSmallRowsAgreeOriginal {a b : Nat} (hb : 0<b) :
    texActualSelectedArithSmallRows (a:=a) (texSmallFourSlotAuthorWord hb)=
      texSmallFourSlotAuthorTable hb := rfl

/-- Independent actual outer header, tagged stationary payload and
return digit. The mutable deeper physical word is not frozen. -/
def texSelectedArithmeticOuterFieldsHeld {b p : Nat}
    (hp : 0<p) (_hB : 0<b) (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (w z : Fin (TexPreparedChildB p b)) : Prop :=
  let h := unitRulerOld hret w
  let h' := unitRulerOld hret z
  let old := texHeaderBody hbody h
  let new := texHeaderBody hbody h'
  stationaryTaggedSlotData hp new=stationaryTaggedSlotData hp old ∧
  stationaryTaggedSlotLast new=stationaryTaggedSlotLast old ∧
  unitRulerBits (stationaryTaggedSlotOld hp new)=unitRulerBits (stationaryTaggedSlotOld hp old) ∧
  texHeaderFlags hbody h'=texHeaderFlags hbody h ∧ unitRulerBits h'=unitRulerBits h ∧
  unitRulerBits z=unitRulerBits w

theorem texSelectedArithSecondReplaceOuterFields {b p : Nat} (hb : 0<ConsumedPackedB b)
    (hp : 0<p) (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) (v : Fin (ConsumedPackedB b)) :
    texSelectedArithmeticOuterFieldsHeld hp hB hbody hret w
      (texFixedSecondBReplace hb hp hB hbody hret w v) := by
  unfold texFixedSecondBReplace
  dsimp only
  exact (texPreparedChildReplaceRawBBankFields hB hp hbody hret w _).2

/-- Exact selected writer custody: the entire deepest old word, both
second ruler guides, actual outer header/return and tagged data are
retained, while the dedicated digit and delimiters are really authored. -/
theorem texActualSelectedArithAuthorCustody {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) (lo hi : Bool) :
    let P := texFixedArithBRead hc hb hp hB hbody hret
    let F := texFixedActualArithAllocatorLens h0 hc hb hp hB hbody hret
    let z := texActualSelectedArithAuthorWord h0 hc hb hp hB hbody hret w lo hi
    consumedPackedKeepB h0 (P z)=consumedPackedKeepB h0 (P w) ∧
    unitRulerBits (texFixedSecondBRead hb hp hB hbody hret z)=
      unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w) ∧
    unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret z))=
      unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret w)) ∧
    texSelectedArithmeticOuterFieldsHeld hp hB hbody hret w z ∧
    F.oldWord z=F.oldWord w ∧ F.digit z=false ∧ F.lo z=lo ∧ F.hi z=hi := by
  intro P F z
  let v := texSmallFourSlotAuthorWord h0 (P w) lo hi
  have exactRead : P z=v :=
    (texFixedArithBReplaceReadAndHoldsRuler hc hb hp hB hbody hret w v).1
  have readFields := texFixedArithBReplaceReadAndHoldsRuler hc hb hp hB hbody hret w v
  have old := (texSmallFourSlotAuthorWordFields h0 (P w) lo hi).1
  have deepest : consumedPackedKeepB h0 (P z)=consumedPackedKeepB h0 (P w) := by
    rw [exactRead]
    exact old
  have outer : texSelectedArithmeticOuterFieldsHeld hp hB hbody hret w z := by
    unfold z texActualSelectedArithAuthorWord texFixedArithBReplace
    dsimp only
    exact texSelectedArithSecondReplaceOuterFields hb hp hB hbody hret w _
  exact ⟨deepest,readFields.2.1,readFields.2.2.1,outer,
    texActualSelectedArithAuthorWordFields h0 hc hb hp hB hbody hret w lo hi⟩

end TwoTapes.Physical.Preparation
