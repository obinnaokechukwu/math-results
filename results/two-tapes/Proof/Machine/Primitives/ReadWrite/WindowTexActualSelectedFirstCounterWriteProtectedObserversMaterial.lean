module
public import WindowTexActualConcreteMovingSuccessCounterFactorsMaterial
public import WindowTexActualEpochLaneGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The corrected first-only low digit write preserves every
actual short ruler and Bp guide read and whole outer guide
payload. The exact concrete allocator's oldWord is independent
of the newly authored digit (no assumed raw word equality). -/
theorem texActualSelectedFirstCounterWriteProtectedObserversMaterial {p b r : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (w : Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) (digit : Bool) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let guide:=fun z=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr z=(1:Fin 2))
    let loB:=fun z=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr z)))
    let hiB:=fun z=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr z)))
    guide (F.put w digit)=guide w ∧ loB (F.put w digit)=loB w ∧ hiB (F.put w digit)=hiB w ∧
    stationarySlotPayload gr (F.put w digit)=stationarySlotPayload gr w :=by
  intro gr F guide loB hiB
  have factors:=texActualConcreteMovingSuccessCounterFactorsMaterial h0 hc hb hp hB hd hr hg
  have old:F.oldWord (F.put w digit)=F.oldWord w:=F.oldPut w digit
  have g1:=factors.1 (F.put w digit)
  have g2:=factors.1 w
  have l1:=factors.2.1 (F.put w digit)
  have l2:=factors.2.1 w
  have h1:=factors.2.2.1 (F.put w digit)
  have h2:=factors.2.2.1 w
  have o1:=factors.2.2.2.1 (F.put w digit)
  have o2:=factors.2.2.2.1 w
  rw [old] at g1 l1 h1 o1
  exact ⟨g1.trans g2.symm,l1.trans l2.symm,h1.trans h2.symm,o1.trans o2.symm⟩

theorem texActualSelectedFirstCounterWriteTapeCustodyMaterial {p b r k : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (D : (Fin (k+1)→Bool)≃Fin r)
    (before after : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) (ALo : Int) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let guide:=fun z=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr z=(1:Fin 2))
    let loB:=fun z=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr z)))
    let hiB:=fun z=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr z)))
    after=overwrite before ALo (F.put (before ALo) true) →
    ∀ z,guide (after z)=guide (before z) ∧ loB (after z)=loB (before z) ∧ hiB (after z)=hiB (before z) ∧
      stationarySlotPayload gr (after z)=stationarySlotPayload gr (before z) ∧
      (∀ l,texEpochLaneGuideRead D hg (after z) l=texEpochLaneGuideRead D hg (before z) l) ∧
      texEpochRecordLeftRead hg (after z)=texEpochRecordLeftRead hg (before z) :=by
  intro gr F guide loB hiB held z
  have f : guide (after z)=guide (before z) ∧ loB (after z)=loB (before z) ∧ hiB (after z)=hiB (before z) ∧
      stationarySlotPayload gr (after z)=stationarySlotPayload gr (before z):=by
    rw [held]
    by_cases atLow:z=ALo
    · subst z
      unfold overwrite
      rw [ite_eq_left rfl]
      exact texActualSelectedFirstCounterWriteProtectedObserversMaterial h0 hc hb hp hB hd hr hg (before ALo) true
    · have other:overwrite before ALo (F.put (before ALo) true) z=before z:=by unfold overwrite; rw [ite_eq_right atLow]
      rw [other]
      exact ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨f.1,f.2.1,f.2.2.1,f.2.2.2,?_,?_⟩
  · intro l
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [f.2.2.2]
  · unfold texEpochRecordLeftRead
    rw [f.2.2.2]

end TwoTapes.Physical.Preparation
