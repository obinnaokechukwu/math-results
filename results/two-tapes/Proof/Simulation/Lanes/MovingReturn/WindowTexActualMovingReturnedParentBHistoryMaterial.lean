module
public import WindowTexActualMovingReturnedOutputMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual independent physical B fields after the same measured
pre/child/two caller/return. The saved-left exception is explicit.
The retained raw guide is read from its native raw control, not
deduced from a child/return mode. -/
theorem texActualMovingReturnedParentBHistoryMaterial {q a b p h k g:Nat}
    (ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h)(E:Fin p≃(Fin k → Fin g×Bool))(blank:Fin g)
    (mode:Fin q)(ordinary:Bool)(Aj Bp W Bc B0 ALo:Int)(m u e j K paid:Nat)
    (center:Fin k → Int)(reverse:Fin k → Bool)(used:Fin k → Nat)
    (logicalOut:TexActualVirtualRecordMaterial k g)
    (x child resumed out:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (stage:TexActualMovingReturnedPhysicalStageMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E blank mode ordinary
      Aj W Bc B0 ALo m u e j K paid center reverse used logicalOut x resumed out)
    (physicalRaw:∀z,z<Bc-1 → texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)))
    (strictExterior:∀z,z<Bc → resumed.tapeB z=child.tapeB z)
    (physicalLeft:∀z,z<Bc-1 → z≠W+Int.ofNat (7*m+1) → texEpochRecordLeftRead hg (child.tapeB z)=texEpochRecordLeftRead hg (x.tapeB z))
    (physicalLast:ordinary=false → ∀z,z<Bc-1 → texEpochRecordLeftRead hg (child.tapeB z)=texEpochRecordLeftRead hg (x.tapeB z))
    (rawHome:∀z,Bp≤z → z≤Bc-2 → decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (x.tapeB z)=(1:Fin 2))=decide (z=Bp))
    (wholeLeft:∀z,W≤z → z≤Bc-2 → texEpochRecordLeftRead hg (x.tapeB z)=decide (z=W)):
    (∀z,Bp≤z → z≤Bc-2 → decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (out.tapeB z)=(1:Fin 2))=decide (z=Bp)) ∧
    (∀z,W≤z → z≤Bc-2 → z≠W+Int.ofNat (7*m+1) → texEpochRecordLeftRead hg (out.tapeB z)=decide (z=W)) ∧
    (ordinary=false → ∀z,W≤z → z≤Bc-2 → texEpochRecordLeftRead hg (out.tapeB z)=decide (z=W)) :=by
  refine ⟨?_,?_,?_⟩
  · intro z lo hi
    have same:=stage.rawHeld z (by omega)
    rw [strictExterior z (by omega)] at same
    have factor:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr
      (out.tapeB z) (x.tapeB z) (same.trans (physicalRaw z (by omega)))
    exact (congrArg (fun t:Fin 2=>decide (t=(1:Fin 2))) factor.2.2.2).trans (rawHome z lo hi)
  · intro z lo hi off
    rw [stage.leftHeld,strictExterior z (by omega),physicalLeft z (by omega) off]
    exact wholeLeft z lo hi
  · intro ordinaryFalse z lo hi
    rw [stage.leftHeld,strictExterior z (by omega),physicalLast ordinaryFalse z (by omega)]
    exact wholeLeft z lo hi

end TwoTapes.Physical.Preparation
