module
public import WindowTexActualLateProjectedRunJoinMaterial
public import WindowTexActualSelectedCounterOldWordParentFieldsMaterial
public import WindowTexActualSelectedMirrorRawParentFieldsMaterial
public import WindowTexActualMovingStageObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The same exact original parent fields held by all three actual
post-child phases. The record data and temporary counter digits
are not part of this observer. It is the selected permanent A,
original header token/flags, stationary endpoint observer, and
separately authored RecordLeft. -/
def texActualSelectedLatePostParentBObserveMaterial
    {a p b r : Nat}(hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<r)
    (w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) :=
  let gr:=texEpochRecordGuidePos hg
  (texActualSharedUnitTokenMaterial hr gr w,
    texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)),
    texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr w)),
    texEpochRecordLeftRead hg w)

/-- Physical post-child return composition, using exactly the same
literal S through actual range3 repaint, code3 prepare/read/write,
and branch19. Repaint holds all B, code3 holds actual raw control
and guide despite writing logical lane data, branch19 holds actual
counter oldWord despite changing its digit. Each implies the same
original parent field observer. The summed chronology follows the
actual two reached seams, never a separately elected endpoint. -/
theorem texActualSelectedLatePostParentFieldsJoinMaterial
    {Q p a b r : Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<r)
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (seed:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (repaintPaid codePaid branchPaid : Nat) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let Aobs:=fun w:Fin (TexActualSuccessShiftA p a)=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let CodeObs:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>
      (stationarySlotPayload gr w,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr w))
    let Bobs:=texActualSelectedLatePostParentBObserveMaterial (a:=TexActualSuccessShiftA p a) hp b0 hc hb hB hd hh hr hg
    let reset:=run S seed repaintPaid
    let branch:=run S reset codePaid
    (∀ t≤repaintPaid,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (run S seed t).tapeB=seed.tapeB) →
    (∀ t≤codePaid,(∀ z,Aobs ((run S reset t).tapeA z)=Aobs (reset.tapeA z)) ∧
      ∀ z,CodeObs ((run S reset t).tapeB z)=CodeObs (reset.tapeB z)) →
    (∀ t≤branchPaid,(run S branch t).tapeA=branch.tapeA ∧
      ∀ z,F.oldWord ((run S branch t).tapeB z)=F.oldWord (branch.tapeB z)) →
    ∀ t≤repaintPaid+codePaid+branchPaid,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      ∀ z,Bobs ((run S seed t).tapeB z)=Bobs (seed.tapeB z) := by
  intro gr F Aobs CodeObs Bobs reset branch repaint code branchHeld
  have first : ∀ t≤repaintPaid,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      ∀ z,Bobs ((run S seed t).tapeB z)=Bobs (seed.tapeB z) := by
    intro t ht
    exact ⟨(repaint t ht).1,fun z=>congrArg Bobs (congrFun (repaint t ht).2 z)⟩
  have second : ∀ t≤codePaid,(∀ z,Aobs ((run S reset t).tapeA z)=Aobs (reset.tapeA z)) ∧
      ∀ z,Bobs ((run S reset t).tapeB z)=Bobs (reset.tapeB z) := by
    intro t ht
    refine ⟨(code t ht).1,?_⟩
    intro z
    let x:=(run S reset t).tapeB z
    let y:=reset.tapeB z
    have guideHeld : stationarySlotPayload gr x=stationarySlotPayload gr y := congrArg Prod.fst ((code t ht).2 z)
    have rawHeld : texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr x)=texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr y) :=
      congrArg Prod.snd ((code t ht).2 z)
    obtain ⟨token,flags,stationary,left⟩:=texActualSelectedMirrorRawParentFieldsMaterial (a:=TexActualSuccessShiftA p a)
      hp b0 hc hb hB hd hh hr hg x y rawHeld guideHeld
    exact Prod.ext token (Prod.ext flags (Prod.ext stationary left))
  have third : ∀ t≤branchPaid,(∀ z,Aobs ((run S branch t).tapeA z)=Aobs (branch.tapeA z)) ∧
      ∀ z,Bobs ((run S branch t).tapeB z)=Bobs (branch.tapeB z) := by
    intro t ht
    refine ⟨fun z=>congrArg Aobs (congrFun (branchHeld t ht).1 z),?_⟩
    intro z
    obtain ⟨token,flags,stationary,left⟩:=texActualSelectedCounterOldWordParentFieldsMaterial (a:=TexActualSuccessShiftA p a)
      hp b0 hc hb hB hd hh hr hg _ _ ((branchHeld t ht).2 z)
    exact Prod.ext token (Prod.ext flags (Prod.ext stationary left))
  have firstTwo:=texActualLateProjectedRunJoinMaterial S seed reset repaintPaid codePaid Aobs Bobs rfl first second
  have seam : run S seed (repaintPaid+codePaid)=branch := texActualMovingRunAddMaterial S seed repaintPaid codePaid
  exact texActualLateProjectedRunJoinMaterial S seed branch (repaintPaid+codePaid) branchPaid Aobs Bobs seam firstTwo third

end TwoTapes.Physical.Preparation
