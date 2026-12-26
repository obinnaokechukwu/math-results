module
public import WindowTexSelectedStartupDeepCountFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/- Literal current selected row and prefix observer proof, now for the
complete original header flags and independent token digit. All actual
row cases and physical writes are the authentic native source. No
new execution or immutable scratch premise is introduced. -/
/-- The complete original active header's two endpoint bits and
independent token-present digit, packed as one finite observer.
This is outside the mutable raw counters/rulers. -/
def texSelectedStartupHeaderDigitsMaterial {b p : Nat}
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (w : Fin (TexPreparedChildB p b)) : Fin (UnitRulerB 4) :=
  unitRulerPack (by decide : 0<4) (texHeaderFlags hbody (unitRulerOld hret w))
    (unitRulerBits (unitRulerOld hret w))

theorem texSelectedStartupHeaderDigitsReadbackMaterial {b p : Nat}
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (x y : Fin (TexPreparedChildB p b))
    (held : texSelectedStartupHeaderDigitsMaterial hbody hret x=texSelectedStartupHeaderDigitsMaterial hbody hret y) :
    texHeaderFlags hbody (unitRulerOld hret x)=texHeaderFlags hbody (unitRulerOld hret y) ∧
    unitRulerBits (unitRulerOld hret x)=unitRulerBits (unitRulerOld hret y) := by
  have fx:=unitRulerPackFields (by decide : 0<4) (texHeaderFlags hbody (unitRulerOld hret x)) (unitRulerBits (unitRulerOld hret x))
  have fy:=unitRulerPackFields (by decide : 0<4) (texHeaderFlags hbody (unitRulerOld hret y)) (unitRulerBits (unitRulerOld hret y))
  exact ⟨fx.1.symm.trans ((congrArg (unitRulerOld (by decide : 0<4)) held).trans fy.1),
    fx.2.symm.trans ((congrArg unitRulerBits held).trans fy.2)⟩

theorem texSelectedStartupFirstCountHeaderFieldsMaterial {r a p b : Nat}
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
    let E:=fun w : Fin (TexFixedArithFullB p b)=>texSelectedStartupHeaderDigitsMaterial hbody hret w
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
    exact ⟨texSelectedStartupDeepBOfFirstRawKeep h0 hc hb hinner hp hB hbody hret _ _ same,congrArg₂ (unitRulerPack (by decide : 0<4)) fields.2.2.2.2.1 fields.2.2.2.2.2.1⟩
  · intro w
    let new:=raw.singleB (texPreparedChildRawB hB hp hbody hret w)
    have fields:=texPreparedChildReplaceRawBBankFields hB hp hbody hret w new
    have exactRaw : texPreparedChildRawB hB hp hbody hret (U.singleB w)=new := fields.1
    have same : consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret (U.singleB w))=
        consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret w) := by
      rw [exactRaw]
      exact raw.seedKeepB _
    exact ⟨texSelectedStartupDeepBOfFirstRawKeep h0 hc hb hinner hp hB hbody hret _ _ same,congrArg₂ (unitRulerPack (by decide : 0<4)) fields.2.2.2.2.1 fields.2.2.2.2.2.1⟩

end TwoTapes.Physical.Preparation
