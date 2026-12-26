module
public import WindowTexActualSelectedAllocatorNavA
public import WindowTexFixedArithBReserve
public import WindowTexPreparedBankCountView

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact permanent deepest A word of the currently selected raw
startup carrier. The allocator's origin/continuation, all rulers and
the independently authored endpoint/metadata are not frozen here. -/
def texSelectedStartupDeepA {r a : Nat} (h0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (TexSelectedAllocatorFullA r a)) : Fin a :=
  consumedPackedKeepB h0 (texSelectedAllocatorNavRead hN hw ha hA hr w)

/-- The exact permanent deepest B word beneath the independent
physical Bp bit and two actual arithmetic/ruler layers. -/
def texSelectedStartupDeepB {p b : Nat} (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) : Fin b :=
  stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret w))

/-- Actual selected A deepest word factors through the first count's
native keepA, without assuming an equality of different controllers. -/
theorem texSelectedStartupDeepAOfFirstCountKeep {r a p b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    ∀ w,texSelectedStartupDeepA h0 hN hw ha hA hr w=
      consumedPackedKeepB h0 (unitRulerOld hN (unitRulerOld hw (U.keepA w))) := by
  intro raw U w
  rfl

/-- The actual raw first-count keeper on B is an entire lower packed
word; the selected deepest B therefore factors through it. This is
not a claim about the weaker outer U.keepB projection. -/
theorem texSelectedStartupDeepBOfFirstRawKeep {p b : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y : Fin (TexFixedArithFullB p b))
    (same : consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret x)=
      consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret y)) :
    texSelectedStartupDeepB h0 hc hb hp hB hbody hret x=
      texSelectedStartupDeepB h0 hc hb hp hB hbody hret y := by
  exact congrArg (fun w=>stationarySlotOld (by decide : 0<2)
    (consumedPackedKeepB h0 (consumedPackedKeepB hc (unaryShortShelfOld hb (unitRulerOld (unaryShortShelfInnerPositive _ (unaryShortShelfInnerPositive _ hb)) w))))) same

/-- Actual first-count and singleton writes preserve the exact deepest
and recordEnd observations. The raw keeper projection is used for B,
not the independent outer metadata field. -/
theorem texSelectedStartupFirstCountDeepFields {r a p b : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
    (∀ w,A (U.singleA w)=A w) ∧
    (∀ w v,B (U.putCount w v)=B w ∧ E (U.putCount w v)=E w) ∧
    (∀ w,B (U.singleB w)=B w ∧ E (U.singleB w)=E w) := by
  intro raw U A B E
  refine ⟨?_,?_,?_⟩
  · intro w
    exact congrArg (fun v=>consumedPackedKeepB ha0 (unitRulerOld hN (unitRulerOld hw v))) (U.seedKeepA w)
  · intro w v
    have fields := texPreparedChildCountStepKeepsAllReservedB (texPreparedAChildCountCodec hA hr raw)
      hB hp hbody hret w v
    have exactRaw : texPreparedChildRawB hB hp hbody hret (U.putCount w v)=
        raw.putCount (texPreparedChildRawB hB hp hbody hret w) v := fields.1
    have same : consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret (U.putCount w v))=
        consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret w) := by
      rw [exactRaw]
      exact raw.countKeep _ _
    exact ⟨texSelectedStartupDeepBOfFirstRawKeep h0 hc hb hinner hp hB hbody hret _ _ same,fields.2.2.1⟩
  · intro w
    let new:=raw.singleB (texPreparedChildRawB hB hp hbody hret w)
    have fields:=texPreparedChildReplaceRawBBankFields hB hp hbody hret w new
    have exactRaw : texPreparedChildRawB hB hp hbody hret (U.singleB w)=new := fields.1
    have same : consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret (U.singleB w))=
        consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret w) := by
      rw [exactRaw]
      exact raw.seedKeepB _
    exact ⟨texSelectedStartupDeepBOfFirstRawKeep h0 hc hb hinner hp hB hbody hret _ _ same,fields.2.2.1⟩

end TwoTapes.Physical.Preparation
