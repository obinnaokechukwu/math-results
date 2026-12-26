module
public import WindowTexActualLateCodeThreeAObserversMaterial
public import WindowTexActualAllocatorMirrorRawArithmeticFactorMaterial
public import WindowTexRefinedActualFullBpPut
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual code3 writer can change returned record data but
cannot change any independent selected A navigation or inner B
arithmetic/Bp guide digit. Outside the actual stationary lane
write addresses the full B word is unchanged. Thus the actual
D-start right guide and the current arithmetic counter are recovered
from the old physical chart, not newly assumed at the next bank. -/
theorem texActualSelectedCodeThreeBranchChartsMaterial {p a b g k U V:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hg:0<g) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (c:Configuration U (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (out:Configuration V (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (D Bc ALo:Int) (m L u:Nat) (center:Fin k→Nat)
    (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (separate:D+Int.ofNat (4*L)<ALo)
    (oldA:∀ z,stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (out.tapeA z))=
      stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (c.tapeA z)))
    (controls:∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)))
    (outside:∀ z,(∀ j i,i<4*m+1 → z≠D+Int.ofNat (center j-2*m+i)) → out.tapeB z=c.tapeB z)
    (rightChart:∀ z,D≤z → z≤Bc-1 →
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (c.tapeB z)=(1:Fin 2))=decide (z=Bc-1)) :
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (out.tapeA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)) ∧
    (∀ z,texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z))=
      texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,D≤z → z≤Bc-1 →
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (out.tapeB z)=(1:Fin 2))=decide (z=Bc-1)) ∧
    ∀ i<u,out.tapeB (ALo+Int.ofNat i)=c.tapeB (ALo+Int.ofNat i) := by
  have nav (z:Int) : texActualMovingStageNavReadMaterial hN hw ha hA hp (out.tapeA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z) := by
    have x:=(texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp (out.tapeA z)).1
    have y:=(texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp (c.tapeA z)).1
    exact x.symm.trans ((congrArg (texActualLateCodeThreeOldNavMaterial hN hw ha hA) (oldA z)).trans y)
  have arith (z:Int):texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z))=
      texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) :=
    texActualAllocatorMirrorRawArithmeticFactorMaterial hg hc hb hp hB hd hh hr (out.tapeB z) (c.tapeB z) (controls z)
  refine ⟨nav,arith,?_,?_⟩
  · intro z lo hi
    have guide:texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (out.tapeB z)=
        texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (c.tapeB z) := by
      unfold texRefinedActualFullBpRead
      rw [arith z]
    rw [guide]
    exact rightChart z lo hi
  · intro i hi
    apply outside
    intro j l hl eq
    have bound:center j-2*m+l≤4*L := by
      have h:=left j
      have r:=right j
      omega
    have le:Int.ofNat (center j-2*m+l)≤Int.ofNat (4*L):=Int.ofNat_le.mpr bound
    have nn:0≤Int.ofNat i:=Int.natCast_nonneg _
    omega

end TwoTapes.Physical.Preparation
