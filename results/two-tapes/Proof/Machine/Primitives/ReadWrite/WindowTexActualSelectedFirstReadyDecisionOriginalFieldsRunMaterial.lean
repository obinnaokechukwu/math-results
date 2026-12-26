module
public import WindowTexActualFirstCounterReadyDecisionObserverRowsMaterial
public import WindowTexActualR6ConcreteFirstCounterMovingPreparationBanksMaterial
public import WindowTexActualSelectedCounterOldWordParentFieldsMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualLateProjectedRowRunCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original permanent A and parent header through both actual
first-only corrected local moving-preparation banks. Each seed is
the attained physical seed; the statement uses the literal tables
of the original chosen factory and holds at every local tick. -/
theorem texActualSelectedFirstReadyDecisionOriginalFieldsRunMaterial {p a b k g r:Nat}
    (hk:0<k) (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1) → Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin g)
    (prep:TexActualR6MovingPreparationBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (same:prep=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA b0 hc hb hp hB hd hh hr hg D E filler) :
    let A:=TexActualSuccessShiftA p a
    let B:=TexEpochRecordGuideSize r*TexFixedArithFullB p b
    let Aobs:=fun w=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)
    (∀ (seed:Configuration 28 A B) t,
      (∀ z,Aobs ((run prep.ready seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      ∀ z,Bobs ((run prep.ready seed t).tapeB z)=Bobs (seed.tapeB z)) ∧
    (∀ (seed:Configuration 20 A B) t,
      (∀ z,Aobs ((run prep.decision seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      ∀ z,Bobs ((run prep.decision seed t).tapeB z)=Bobs (seed.tapeB z)) :=by
  intro A B Aobs Bobs
  let lane:Fin k:=⟨0,hk⟩
  let gr:=texEpochRecordGuidePos hg
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
  let guide:=fun w:Fin B=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
  let loB:=fun w:Fin B=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let hiB:=fun w:Fin B=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  have oldFactor:∀ x y:Fin B,F.oldWord x=F.oldWord y → Bobs x=Bobs y:=by
    intro x y eq
    have held:=texActualSelectedCounterOldWordParentFieldsMaterial (a:=a) hp b0 hc hb hB hd hh hr hg x y eq
    exact Prod.ext held.1 held.2.1
  have chosen:=texActualFirstCounterReadyDecisionObserverRowsMaterial hN hw ha hA hp loB hiB guide F D hg lane Aobs Bobs
    (fun _ _ eq=>congrArg (consumedPackedKeepB h0) eq)
    (texActualHeaderDigitRawFactorMaterial hd hr gr) oldFactor
  have readyRows:TexActualSelectedPhysicalObserverRowsMaterial prep.ready Aobs Bobs:=by rw [same]; exact chosen.1
  have decisionRows:TexActualSelectedPhysicalObserverRowsMaterial prep.decision Aobs Bobs:=by rw [same]; exact chosen.2
  exact ⟨fun seed=>texActualLateProjectedRowRunCustodyMaterial prep.ready Aobs Bobs readyRows seed,
    fun seed=>texActualLateProjectedRowRunCustodyMaterial prep.decision Aobs Bobs decisionRows seed⟩

end TwoTapes.Physical.Preparation
