module
public import WindowTexActualSelectedFirstStageBReadMaterial
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact retained selected B short ruler in the physical carrier
gives the stage's actual G.oldWord short-low/short-high input.
The arithmetic high is likewise the real arithmetic counter high,
rather than a slot-short or guide endpoint. -/
theorem texActualSelectedFirstStageShortBChartMaterial {b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (tape : Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (B0 Bc : Int) (m : Nat)
    (short : ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (tape (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (arithHigh : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (tape (Bc-2)))))=true) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr
    let G:=texActualOuterGuideSlotCounterLens gr F
    let shortB:=fun w : Fin (TexEpochRecordGuideSize g*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))=>
      stationarySlotOld (h:=4) (by decide : 0<2)
        (stationarySlotPayload (h:=2*(p*(4*(4*(4*(4*(2*b))))))) (by decide : 0<8)
          (stationarySlotOld (h:=8*(2*(p*(4*(4*(4*(4*(2*b)))))))) gr w))
    (∀ i<m,let w:=G.oldWord (tape (B0+Int.ofNat i))
      rulerLowBit (shortB w)=decide (i=0) ∧ rulerHighBit (shortB w)=decide (i+1=m)) ∧
    G.hi (tape (Bc-2))=true := by
  intro gr F G shortB
  refine ⟨?_,?_⟩
  · intro i cap
    have reader : shortB (G.oldWord (tape (B0+Int.ofNat i)))=
        unitRulerBits (texFixedSecondBRead hb hp hB hd hr
          (stationarySlotOld gr (tape (B0+Int.ofNat i)))) :=
      texActualSelectedFirstStageBRead h0 hc hb hp hB hd hr gr (tape (B0+Int.ofNat i))
    change rulerLowBit (shortB (G.oldWord (tape (B0+Int.ofNat i))))=decide (i=0) ∧
      rulerHighBit (shortB (G.oldWord (tape (B0+Int.ofNat i))))=decide (i+1=m)
    rw [reader]
    exact short i cap
  · change rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld gr (tape (Bc-2)))))=true
    exact arithHigh

end TwoTapes.Physical.Preparation
