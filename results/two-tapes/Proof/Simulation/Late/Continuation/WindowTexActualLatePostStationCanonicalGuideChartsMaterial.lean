module
public import WindowTexActualSelectedLateCodeThreeOldHomeReadMaterial
public import WindowTexActualConcreteMovingSuccessCounterFactorsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One genuine selected Bp/parent-right physical chart determines
all independent code3 home and right guide readbacks of the actual
old packed word and chosen counter, without an extra guide premise. -/
theorem texActualLatePostStationCanonicalGuideChartsMaterial {p b r:Nat}
    (hg:0<r) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (station:Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (Bp Bc ALo maxB:Int) (s L:Nat) (sp:0<s)
    (separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo) (arithLo:ALo≤Bc-2) (maxBound:maxB≤Bc-2)
    (chart:∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (station z)=
      if z=Bp ∨ z=Bc-1 then 1 else 0) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let oldHome:=texActualSelectedLateCodeThreeOldHomeReadMaterial h0 hc hb hB
    let guide:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let view:=fun w:Fin (TexEpochRecordGuideSize r*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))=>
      stationarySlotPayload (by decide:0<8) (stationarySlotOld gr w)
    let homeB:=fun w=>decide (stationarySlotPayload (h:=4) (by decide:0<2) (view w)=1)
    (∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr
      (stationarySlotOld gr (station z)))))=decide (z=Bp)) ∧
    (∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (station (Bp+Int.ofNat i)))))))=decide (i=0)) ∧
    (∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → guide (station z)=decide (z=Bc-1)) ∧
    ∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (station z))=decide (z=Bp) := by
  intro gr F oldHome guide view homeB
  have stationGuide (z:Int)(lo:Bp≤z)(hi:z≤Bc-1):
      guide (station z)=decide (z=Bp ∨ z=Bc-1) := by
    change decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (station z)=1)=_
    rw [chart z lo hi]
    by_cases tag:z=Bp ∨ z=Bc-1
    · simp [tag]
    · simp [tag]
  have leftGuide (z:Int)(lo:Bp≤z)(hi:z≤Bc-2):guide (station z)=decide (z=Bp) := by
    have away:z≠Bc-1:=by omega
    simpa [away] using stationGuide z lo (by omega)
  have home (z:Int):oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr
      (stationarySlotOld gr (station z)))))=guide (station z):=
    texActualSelectedLateCodeThreeOldHomeFactorMaterial hg h0 hc hb hp hB hd hr (station z)
  have rawHome (z:Int):homeB (F.oldWord (station z))=guide (station z):=
    ((texActualConcreteMovingSuccessCounterFactorsMaterial h0 hc hb hp hB hd hr hg).1 (station z)).symm
  refine ⟨?_,?_,?_,?_⟩
  · intro z lo hi
    exact (home z).trans (leftGuide z lo hi)
  · intro i hi
    let z:=Bp+Int.ofNat i
    have le:Int.ofNat i≤Int.ofNat (s+4*L):=Int.ofNat_le.mpr hi
    have cast:Int.ofNat (s+4*L)=Int.ofNat s+Int.ofNat (4*L):=(Int.ofNat_add_ofNat _ _).symm
    rw [cast] at le
    have nn:0≤Int.ofNat i:=Int.natCast_nonneg _
    have zLo:Bp≤z:=by change Bp≤Bp+Int.ofNat i; omega
    have zHi:z≤Bc-2:=calc
      z=Bp+Int.ofNat i:=rfl
      _≤Bp+(Int.ofNat s+Int.ofNat (4*L)):=Int.add_le_add_left le Bp
      _=Bp+Int.ofNat s+Int.ofNat (4*L):=by omega
      _≤Bc-2:=by omega
    have body:oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr
        (stationarySlotOld gr (station z)))))=decide (z=Bp):=
      (home z).trans (leftGuide z zLo zHi)
    have same:decide (z=Bp)=decide (i=0):=by
      by_cases zero:i=0
      · subst i
        simp [z]
      · have away:z≠Bp:=by dsimp [z]; omega
        simp [zero,away]
    exact body.trans same
  · intro z lo hi
    have positive:Int.ofNat s>0:=Int.ofNat_lt.mpr sp
    have away:z≠Bp:=by omega
    simpa [away] using stationGuide z (by omega) hi
  · intro z lo hi
    exact (rawHome z).trans (leftGuide z lo (hi.trans maxBound))

end TwoTapes.Physical.Preparation
