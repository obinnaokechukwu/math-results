module
public import WindowTexFixedArithBReserve
public import WindowTexRefinedActualBpObservationMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original Bp guide is the already allocated independent
payload bit below both arithmetic planes. Replace only that bit,
using the actual selected raw setter, not an additional alphabet
or inferred move. -/
def texRefinedActualBpGuidePut {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) (tag : Fin 2) : Fin (TexFixedArithFullB p b) :=
  let raw := texFixedArithBRead hc hb hp hB hbody hret w
  let old := consumedPackedKeepB h0 raw
  let packed := stationarySlotWord tag (stationarySlotOld (by decide : 0<2) old)
  let inner := unitRulerPack h0 packed (unitRulerBits (consumedPackedInner h0 raw))
  let new := unitRulerPack (consumedInnerPositive (2*b) h0) inner (unitRulerBits raw)
  texFixedArithBReplace hc hb hp hB hbody hret w new

/-- Exact readback of genuine Bp bit writer and independent inner
arithmetic and deepest old word custody, in the same selected
carrier. The unchanged outer fields include both original ruler
pairs, corrected short shelf, and literal header/return observations. -/
theorem texRefinedActualBpGuidePutFields {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) (tag : Fin 2) :
    let rd := texFixedArithBRead hc hb hp hB hbody hret
    let out := texRefinedActualBpGuidePut h0 hc hb hp hB hbody hret w tag
    let W := consumedPackedKeepB h0 (rd w)
    let V := consumedPackedKeepB h0 (rd out)
    stationarySlotPayload (by decide : 0<2) V=tag ∧
    stationarySlotOld (by decide : 0<2) V=stationarySlotOld (by decide : 0<2) W ∧
    unitRulerBits (rd out)=unitRulerBits (rd w) ∧
    unitRulerBits (consumedPackedInner h0 (rd out))=unitRulerBits (consumedPackedInner h0 (rd w)) ∧
    unitRulerBits (texFixedSecondBRead hb hp hB hbody hret out)=unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w) ∧
    unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret out))=
      unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret w)) ∧
    texRefinedActualShortShelfObservation hb hp hB hbody hret out=
      texRefinedActualShortShelfObservation hb hp hB hbody hret w ∧
    texRefinedActualLocalHeaderObservation hbody hret out=
      texRefinedActualLocalHeaderObservation hbody hret w := by
  intro rd out W V
  let raw := rd w
  let packed := stationarySlotWord tag (stationarySlotOld (by decide : 0<2) W)
  let inner := unitRulerPack h0 packed (unitRulerBits (consumedPackedInner h0 raw))
  let new := unitRulerPack (consumedInnerPositive (2*b) h0) inner (unitRulerBits raw)
  have actual : out=texFixedArithBReplace hc hb hp hB hbody hret w new := rfl
  obtain ⟨read,second,count,live,first,last⟩ :=
    texFixedArithBReplaceReadAndHoldsRuler hc hb hp hB hbody hret w new
  have readout : rd out=new := by rw [actual]; exact read
  have top := unitRulerPackFields (consumedInnerPositive (2*b) h0) inner (unitRulerBits raw)
  have mid := unitRulerPackFields h0 packed (unitRulerBits (consumedPackedInner h0 raw))
  have innerRead : consumedPackedInner h0 (rd out)=inner := by
    rw [readout]
    exact top.1
  have Vread : V=packed := by
    unfold V consumedPackedKeepB
    rw [innerRead]
    exact mid.1
  have rbits : unitRulerBits (rd out)=unitRulerBits raw := by rw [readout]; exact top.2
  have ibits : unitRulerBits (consumedPackedInner h0 (rd out))=
      unitRulerBits (consumedPackedInner h0 raw) := by rw [innerRead]; exact mid.2
  have shelf : texRefinedActualShortShelfObservation hb hp hB hbody hret out=
      texRefinedActualShortShelfObservation hb hp hB hbody hret w := by
    rw [actual]
    unfold texFixedArithBReplace
    exact texRefinedActualSecondReplaceHoldsShortShelf hb hp hB hbody hret w _
  have header : texRefinedActualLocalHeaderObservation hbody hret out=
      texRefinedActualLocalHeaderObservation hbody hret w := by
    rw [actual]
    unfold texFixedArithBReplace
    exact texRefinedActualSecondReplaceHoldsHeader hb hp hB hbody hret w _
  refine ⟨?_,?_,rbits,ibits,actual.symm ▸ second,actual.symm ▸ count,shelf,header⟩
  · rw [Vread]
    exact stationarySlotPayload_word (by decide : 0<2) _ _
  · rw [Vread]
    exact stationarySlotOld_word (by decide : 0<2) _ _

end TwoTapes.Physical.Preparation
