module
public import WindowTexPreparedLiftSixBank
public import WindowTexPreparedChildCountReservedBFields

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual finite prepared ABI used at the initialized child's
first entry; no field is added for bank selection or recursion depth. -/
def texPreparedBankCountCodec {a b r p pa pb : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb) :
    UnaryCountCodec (TexPreparedChildA r a) (TexPreparedChildB p b) pa (TexChildHeaderAlphabet p) :=
  texReturnProtectedCountCodec hret
    (texHeaderUnaryCountCodec
      (texNestedChildCountCodec (texPreparedAChildCountCodec hA hr raw) hb hp) hbody)

/-- Physical ruler tests read the very same raw ruler digits as the
verified AB and BA banks, via their actual protected projections. -/
def texPreparedBankRulerView {a b r p pa pb : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    {raw : UnaryCountCodec (ConsumedPackedA a) b pa pb}
    (V : UnaryCountRulerView raw) :
    UnaryCountRulerView (texPreparedBankCountCodec hA hr hb hp hbody hret raw) where
  lowA w := V.lowA (texPreparedChildRawA hA hr w)
  highA w := V.highA (texPreparedChildRawA hA hr w)
  lowB w := V.lowB (texPreparedChildRawB hb hp hbody hret w)
  highB w := V.highB (texPreparedChildRawB hb hp hbody hret w)
  seedA := by
    intro w
    let u := raw.singleA (texPreparedChildRawA hA hr w)
    have held := (texPreparedChildReplaceRawAFields hA hr w u).1
    change V.lowA (texPreparedChildRawA hA hr (texPreparedChildReplaceRawA hA hr w u))=true ∧
      V.highA (texPreparedChildRawA hA hr (texPreparedChildReplaceRawA hA hr w u))=true
    rw [held]
    exact V.seedA (texPreparedChildRawA hA hr w)
  seedB := by
    intro w
    let u := raw.singleB (texPreparedChildRawB hb hp hbody hret w)
    have held := (texPreparedChildReplaceRawBBankFields hb hp hbody hret w u).1
    change V.lowB (texPreparedChildRawB hb hp hbody hret (texPreparedChildReplaceRawB hb hp hbody hret w u))=true ∧
      V.highB (texPreparedChildRawB hb hp hbody hret (texPreparedChildReplaceRawB hb hp hbody hret w u))=true
    rw [held]
    exact V.seedB (texPreparedChildRawB hb hp hbody hret w)

/-- Counting changes just the raw consumed bit, so the real raw ruler's
protected outer bits still supply the same scheduler ruler tests. -/
theorem texPreparedBankCountKeepsRuler {a b r p pa pb : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    {raw : UnaryCountCodec (ConsumedPackedA a) b pa pb}
    (V : UnaryCountRulerView raw)
    (low : ∀ w v, V.lowB (raw.putCount w v)=V.lowB w)
    (high : ∀ w v, V.highB (raw.putCount w v)=V.highB w) :
    let C := texPreparedBankCountCodec hA hr hb hp hbody hret raw
    let W := texPreparedBankRulerView hA hr hb hp hbody hret V
    (∀ w v, W.lowB (C.putCount w v)=W.lowB w) ∧
    (∀ w v, W.highB (C.putCount w v)=W.highB w) := by
  intro C W
  constructor
  · intro w v
    let u := raw.putCount (texPreparedChildRawB hb hp hbody hret w) v
    have held := (texPreparedChildReplaceRawBBankFields hb hp hbody hret w u).1
    change V.lowB (texPreparedChildRawB hb hp hbody hret (texPreparedChildReplaceRawB hb hp hbody hret w u))=
      V.lowB (texPreparedChildRawB hb hp hbody hret w)
    rw [held]
    exact low _ _
  · intro w v
    let u := raw.putCount (texPreparedChildRawB hb hp hbody hret w) v
    have held := (texPreparedChildReplaceRawBBankFields hb hp hbody hret w u).1
    change V.highB (texPreparedChildRawB hb hp hbody hret (texPreparedChildReplaceRawB hb hp hbody hret w u))=
      V.highB (texPreparedChildRawB hb hp hbody hret w)
    rw [held]
    exact high _ _

end TwoTapes.Physical.Preparation
