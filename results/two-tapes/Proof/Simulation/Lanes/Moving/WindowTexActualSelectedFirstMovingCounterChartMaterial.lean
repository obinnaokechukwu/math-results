module
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexCounterActualArbitrarySlotDecision

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine moving inlet counter: complete measured all-lane
preparation holds raw control and final10 echoes both tapes.
Consequently the observed actual cue's bounded counter ruler and
value zero remain at the exact attained first ready configuration. -/
theorem texActualSelectedFirstMovingCounterChartMaterial {p b h : Nat}
    (hg : 0<h) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (ALo : Int) (u : Nat)
    (cue attained ready : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) :
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (attained z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (cue z))) →
    ready=attained →
    (∀ i<u,let w:=cue (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (cue (ALo+Int.ofNat i)))=0 →
    (∀ i<u,let w:=ready (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (ready (ALo+Int.ofNat i)))=0 :=by
  intro F rawHeld echo marks zero
  subst ready
  have fields (z : Int):F.digit (attained z)=F.digit (cue z)∧F.lo (attained z)=F.lo (cue z)∧F.hi (attained z)=F.hi (cue z):=
    let held:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr (attained z) (cue z) (rawHeld z)
    ⟨held.1,held.2.1,held.2.2.1⟩
  refine ⟨?_,?_⟩
  · intro i hi
    exact ⟨(fields _).2.1.trans (marks i hi).1,(fields _).2.2.trans (marks i hi).2⟩
  · rw [←zero]
    exact texSlotCounterValueCongr u _ _ (fun i _hi=>(fields (ALo+Int.ofNat i)).1)

end TwoTapes.Physical.Preparation
