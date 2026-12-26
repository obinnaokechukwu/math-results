module
public import WindowTexActualEpochRootProductOrdinaryInputMaterial
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected B master/ruler/header carrier positivity,
separate from A and from the final concrete Fin word. -/
structure TexActualFiniteSelectedRootBAlphabetMaterial (base p h : Nat) where
  h0 : 0<2*UnitRulerB base
  hc : 0<TexFixedArithBase (UnitRulerB base)
  hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))
  hB : 0<TexFixedArithRaw (UnitRulerB base)
  hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))
  hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
  hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
  hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))
  fullB : 0<TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)

theorem texActualFiniteSelectedRootBAlphabetMaterial (base p h : Nat)
    (basePositive : 0<base) (pPos : 0<p) (hPos : 0<h):
    TexActualFiniteSelectedRootBAlphabetMaterial base p h :=by
  have rulerPos (n : Nat) (hn : 0<n) : 0<UnitRulerB n:=Nat.mul_pos hn (by decide)
  have packedPos (n : Nat) (hn : 0<n) : 0<ConsumedPackedB n:=rulerPos _ (rulerPos _ hn)
  have h0 : 0<2*UnitRulerB base:=Nat.mul_pos (by decide) (rulerPos _ basePositive)
  have hc : 0<TexFixedArithBase (UnitRulerB base):=packedPos _ h0
  have hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)):=packedPos _ hc
  have hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))):=rulerPos _ (packedPos _ hb)
  have hB : 0<TexFixedArithRaw (UnitRulerB base):=packedPos _ hinner
  have hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))):=Nat.mul_pos (by decide) (Nat.mul_pos pPos (rulerPos _ hB))
  have hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))):=rulerPos _ hd
  have hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))):=packedPos _ hd
  have fullB : 0<TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base):=
    Nat.mul_pos (Nat.mul_pos (by decide) hPos) (rulerPos _ hr)
  exact ⟨h0,hc,hb,hB,hd,hh,hr,hinner,fullB⟩

end TwoTapes.Physical.Preparation
