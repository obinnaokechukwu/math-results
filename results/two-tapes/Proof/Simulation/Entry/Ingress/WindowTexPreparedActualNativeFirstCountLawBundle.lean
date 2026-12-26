module
public import WindowTexPreparedLiftedLocalBankLaw
public import WindowTexPreparedActualAFramePainter
public import WindowTexPreparedInnerShortCopyFields
public import WindowTexConsumedPackedRawLocalBankLaw

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual current native prepared first count: two concrete
six-state packed lifts satisfy the genuine local bank law,
the actual A painter tests the same function, and marking the
first count bit preserves both ruler digits and the *separate*
short-shelf active/first/last bits. These are the original native
FromEntry prerequisites on the actual physical fields. -/
theorem texPreparedActualNativeFirstCountLawBundle {a d r p : Nat}
    (ha : 0<a) (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (hd : 0<d) (hs : 0<UnaryShortShelfB d)
    (hb : 0<UnitRulerB (UnaryShortShelfB d))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))))))) :
    let raw := packedUnaryCount a (UnitRulerB (UnaryShortShelfB d)) ha hb
      (fun _=>false) (fun _=>false) (fun _=>false)
    let Vraw := texConsumedPackedOuterRulerView ha hb (fun _=>false) (fun _=>false) (fun _=>false)
    let C := texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let V := texPreparedBankRulerView hA hr hB hp hbody hret Vraw
    let A := texPreparedActualAFramePainter ha hb hr hp hA hB hbody hret
    let ab := texPreparedLiftSixBank hA hr hB hp hbody hret
      (rulerDoubleTable (consumedPackedAB a (UnitRulerB (UnaryShortShelfB d)) ha hb))
    let ba := texPreparedLiftSixBank hA hr hB hp hbody hret
      (rulerSwapTable (rulerDoubleTable (consumedPackedBA a (UnitRulerB (UnaryShortShelfB d)) ha hb)))
    let S := texPreparedChildInnerShortCopyFields ha hA hr hd hs hb hB hp hbody hret
    A.lowB=V.lowB ∧ unaryCountLocalBankLaw V ab ba ∧
    (∀ w v,V.lowB (C.putCount w v)=V.lowB w) ∧
    (∀ w v,V.highB (C.putCount w v)=V.highB w) ∧
    (∀ w v,S.live (C.putCount w v)=S.live w ∧
      S.first (C.putCount w v)=S.first w ∧ S.last (C.putCount w v)=S.last w) := by
  intro raw Vraw C V A ab ba S
  have same : A.lowB=V.lowB :=
    (texPreparedActualAFramePainterMatchesRuler ha hb hr hp hA hB hbody hret
      (fun _=>false) (fun _=>false) (fun _=>false)).1
  have banks : unaryCountLocalBankLaw V ab ba :=
    texPreparedLiftedLocalBankLaw hA hr hB hp hbody hret Vraw _ _
      (texConsumedPackedRawLocalBankLaw ha hb (fun _=>false) (fun _=>false) (fun _=>false))
  obtain ⟨keepLow,keepHigh⟩ := texPreparedBankCountKeepsRuler hA hr hB hp hbody hret Vraw
    (fun w v=>congrArg rulerLowBit (consumedPackedMarkOuter hb w v))
    (fun w v=>congrArg rulerHighBit (consumedPackedMarkOuter hb w v))
  refine ⟨same,banks,keepLow,keepHigh,?_⟩
  intro w v
  let old := texPreparedChildRawB hB hp hbody hret w
  have rawEq : texPreparedChildRawB hB hp hbody hret (C.putCount w v)=raw.putCount old v :=
    (texPreparedChildReplaceRawBBankFields hB hp hbody hret w (raw.putCount old v)).1
  have shelfEq :
      unitRulerOld hs (consumedPackedKeepB hb (texPreparedChildRawB hB hp hbody hret (C.putCount w v)))=
      unitRulerOld hs (consumedPackedKeepB hb old) := by
    rw [rawEq]
    exact congrArg (unitRulerOld hs) (consumedPackedMarkFields hb old v).1
  exact ⟨congrArg (unaryShortShelfActive hd) shelfEq,
    congrArg unaryShortShelfFirst shelfEq,congrArg unaryShortShelfLast shelfEq⟩

end TwoTapes.Physical.Preparation
