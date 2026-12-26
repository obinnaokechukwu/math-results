module
public import WindowTexActualAllocatorMirrorRawArithmeticFactorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual stationary record write may change record data; its genuine
raw-control projection still determines both physical short and
arithmetic readers. The full parent header stays outside every
selected stationary write address. No global oldWord equality. -/
theorem texActualLateCodeThreeWriterBControlsMaterial {p b g k:Nat}
    (hg:0<g) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (old writer:Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (Bp Bc B0:Int) (m s:Nat) (center:Fin k→Nat)
    (controls:∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (writer z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (old z)))
    (outside:∀ z,(∀ j i,i<4*m+1 → z≠Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)) → writer z=old z)
    (short:∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (old (B0+Int.ofNat i));
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (guide:∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (old z)=
      if z=Bp ∨ z=Bc-1 then 1 else 0) :
    (∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (writer (B0+Int.ofNat i));
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m)) ∧
    (∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (writer z)=
      if z=Bp ∨ z=Bc-1 then 1 else 0) ∧
    ∀ i<s,writer (Bp+Int.ofNat i)=old (Bp+Int.ofNat i) := by
  have second (z:Int) : texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (writer z))=
      texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (old z)) := by
    have rawGuide := congrArg (fun t=>t.2.2.2.2) (controls z)
    have raw : texPreparedChildRawB hB hp hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (writer z))=
        texPreparedChildRawB hB hp hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (old z)) := by
      exact congrArg (unitRulerOld hB) rawGuide
    unfold texFixedSecondBRead
    rw [raw]
  have arith (z:Int):texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (writer z))=
      texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (old z)) :=
    texActualAllocatorMirrorRawArithmeticFactorMaterial hg hc hb hp hB hd hh hr (writer z) (old z) (controls z)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    dsimp only
    rw [second (B0+Int.ofNat i)]
    exact short i hi
  · intro z lo hi
    have eq:texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (writer z)=
        texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (old z) := by
      unfold texRefinedActualFullBpRead
      rw [arith z]
    exact eq.trans (guide z lo hi)
  · intro i hi
    apply outside
    intro j l hl eq
    have lt:Int.ofNat i<Int.ofNat s:=Int.ofNat_lt.mpr hi
    have nn:0≤Int.ofNat (center j-2*m+l):=Int.natCast_nonneg _
    omega

end TwoTapes.Physical.Preparation
