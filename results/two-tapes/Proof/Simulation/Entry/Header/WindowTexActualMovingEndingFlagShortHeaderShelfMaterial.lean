module
public import WindowTexActualMovingCausalPrefixPacketMaterial
public import WindowTexActualMirrorRawShortShelfHeaderFactorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The literal short B ruler and original parent header/shelf at
the actual flag. Short comes from the same returned child through
the preserved raw mirror; earlier header/shelf comes from the
actual unchanged allocator reference below W. -/
theorem texActualMovingEndingFlagShortHeaderShelfMaterial {q a b p h k g:Nat}
    (ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h)(E:Fin p≃(Fin k → Fin g×Bool))(blank:Fin g)
    (mode:Fin q)(ordinary:Bool)(Aj Bp W Bc B0 ALo:Int)(s m u e j K paid:Nat)
    (center:Fin k → Int)(reverse:Fin k → Bool)(used:Fin k → Nat)
    (logicalOut:TexActualVirtualRecordMaterial k g)
    (x resumed out flag:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (stage:TexActualMovingReturnedPhysicalStageMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E blank mode ordinary
      Aj W Bc B0 ALo m u e j K paid center reverse used logicalOut x resumed out)
    (referenceB:Int → Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (shortRoom:∀ i<m,B0+Int.ofNat i<Bc) (headerRoom:Bp+Int.ofNat s≤W) (scale:e≤s):
    let gr:=texEpochRecordGuidePos hg
    let second:=fun w=>texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)
    let shelf:=fun w=>texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr w)
    let header:=fun w=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr w))
    (∀ z,stationarySlotOld gr (flag.tapeB z)=stationarySlotOld gr (out.tapeB z)) →
    (∀ z,z<W → flag.tapeB z=referenceB z) →
    (∀ i<s,header (referenceB (Bp+Int.ofNat i))=decide (i+1=s)) →
    (∀ i<e,let w:=shelf (referenceB (Bp+Int.ofNat i));unaryShortShelfActive hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) →
    (∀ i<m,let w:=second (flag.tapeB (B0+Int.ofNat i));rulerLowBit (unitRulerBits w)=decide (i=0)∧rulerHighBit (unitRulerBits w)=decide (i+1=m)) ∧
    (∀ i<s,header (flag.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) ∧
    (∀ i<e,let w:=shelf (flag.tapeB (Bp+Int.ofNat i));unaryShortShelfActive hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) := by
  intro gr second shelf header rawBefore leftBefore headerRef shelfRef
  refine ⟨?_,?_,?_⟩
  · intro i hi
    let z:=B0+Int.ofNat i
    have mirror:texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (flag.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (resumed.tapeB z)):=
      (congrArg (texEpochMirrorRawControl hp hd hh hr) (rawBefore z)).trans (stage.rawHeld z (shortRoom i hi))
    have eq:second (flag.tapeB z)=second (resumed.tapeB z):=
      (texActualMirrorRawShortShelfHeaderFactorMaterial hg hb hp hB hd hh hr (flag.tapeB z) (resumed.tapeB z) mirror).1
    change rulerLowBit (unitRulerBits (second (flag.tapeB z)))=decide (i=0)∧rulerHighBit (unitRulerBits (second (flag.tapeB z)))=decide (i+1=m)
    rw [eq]
    exact stage.resumeShort i hi
  · intro i hi
    have addr:Bp+Int.ofNat i<W:=(Int.add_lt_add_left (Int.ofNat_lt.mpr hi) Bp).trans_le headerRoom
    rw [leftBefore _ addr]
    exact headerRef i hi
  · intro i hi
    have addr:Bp+Int.ofNat i<W:=(Int.add_lt_add_left (Int.ofNat_lt.mpr (hi.trans_le scale)) Bp).trans_le headerRoom
    rw [leftBefore _ addr]
    exact shelfRef i hi

end TwoTapes.Physical.Preparation
