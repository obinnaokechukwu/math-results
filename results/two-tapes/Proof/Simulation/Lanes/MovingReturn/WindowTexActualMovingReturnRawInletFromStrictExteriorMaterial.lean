module
public import WindowTexActualMovingReturnRawInletAddressBoundsMaterial
public import WindowTexCounterActualArbitrarySlotDecision
public import WindowTexActualMirrorRawShortShelfHeaderFactorMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexActualEnlargedMovingReturnGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual local pre writes preserve the native B raw controls below the
caller; the one strictly smaller actual return preserves whole words
there. The caller Bp digit is transported independently (its code2 row
is not a raw echo). This proves the real return inlet chart, without
a guessed high, counter or earlier right guide. -/
theorem texActualMovingReturnRawInletFromStrictExteriorMaterial {p b h:Nat}
    (hg:0<h) (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (s k j:Nat) (positive:0<s) (Bp:Int)
    (before child resumed:Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)):
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let B0:=W+Int.ofNat (((k+10)+1)*m-1)
    let Bc:=W+Int.ofNat (((k+10)+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let short:=fun w=>unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w))
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    (∀ i<m,let w:=short (before (B0+Int.ofNat i));rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)) →
    (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → guide (before z)=decide (z=Bc-1)) →
    (∀ i<u,let w:=before (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (before (ALo+Int.ofNat i)))=j →
    (∀ z,z<Bc-1 → texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (child z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (before z))) →
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (child (Bc-1))=1 →
    (∀ z,z<Bc → resumed z=child z) →
    (∀ i<m,let w:=short (resumed (B0+Int.ofNat i));rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)) ∧
    (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → guide (resumed z)=decide (z=Bc-1)) ∧
    (∀ i<u,let w:=resumed (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (resumed (ALo+Int.ofNat i)))=j :=by
  intro L m u W B0 Bc ALo gr F short guide shortIn right marks value raw caller exterior
  have mp:0<m:=Nat.two_pow_pos _
  have up:0<u:=by
    change 0<min s (2+s.log2/5)
    exact Nat.lt_min.mpr ⟨positive,by omega⟩
  obtain ⟨shortBound,arithBound⟩:=texActualMovingReturnRawInletAddressBoundsMaterial k m u W mp up
  have rawResume (z:Int)(hz:z<Bc-1):texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (resumed z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (before z)):=by
    rw [exterior z (by omega)]
    exact raw z hz
  have counter (z:Int)(hz:z<Bc-1):F.digit (resumed z)=F.digit (before z) ∧ F.lo (resumed z)=F.lo (before z) ∧
      F.hi (resumed z)=F.hi (before z) ∧
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (resumed z)=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (before z):=
    texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr (resumed z) (before z) (rawResume z hz)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have held:short (resumed (B0+Int.ofNat i))=short (before (B0+Int.ofNat i)):=congrArg unitRulerBits
      (texActualMirrorRawShortShelfHeaderFactorMaterial hg hb hp hB hd hh hr (resumed (B0+Int.ofNat i)) (before (B0+Int.ofNat i))
        (rawResume _ (shortBound i hi))).1
    rw [held]
    exact shortIn i hi
  · intro z lo hi
    by_cases eq:z=Bc-1
    · subst z
      have same:resumed (Bc-1)=child (Bc-1):=exterior _ (by omega)
      simp [guide,same,caller]
    · have held:guide (resumed z)=guide (before z):=congrArg (fun x=>decide (x=(1:Fin 2))) (counter z (by omega)).2.2.2
      exact held.trans (right z lo hi)
  · intro i hi
    have fact:=counter _ (arithBound i hi)
    exact ⟨fact.2.1.trans (marks i hi).1,fact.2.2.1.trans (marks i hi).2⟩
  · have each (i:Nat)(hi:i<u):F.digit (resumed (ALo+Int.ofNat i))=F.digit (before (ALo+Int.ofNat i)):=(counter _ (arithBound i hi)).1
    exact (texSlotCounterValueCongr u _ _ each).trans value

end TwoTapes.Physical.Preparation
