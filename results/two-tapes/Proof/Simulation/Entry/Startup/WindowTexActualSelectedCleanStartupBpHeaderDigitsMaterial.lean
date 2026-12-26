module
public import WindowTexSelectedFullStartupRawHeaderRowsMaterial
public import WindowTexActualR6CleanStampedFullStartupProjectionMaterial
public import WindowTexActualSelectedFullStartupOuterTable
public import WindowTexActualBpIngressProtectedFieldsMaterial
public import WindowTexActualSharedUnitRawSetterMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual full raw startup retains the complete active header
observer at every paid clock. The exact clean-stamped projection and
the actual Bp protected-field transfer carry those same independent
token/first/last digits to the reached fixed-program ingress. The
supplied before/after tapes are the same actual local startup and
Bp witnesses, not an independently elected header or a flags-to-token
inference. The zero-time outer seed retains the entering raw B. -/
theorem texActualSelectedCleanStartupBpHeaderDigitsMaterial {a b r p g k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (K : Nat)
    (entry : Configuration 116 (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (t : Nat) (before after : Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let raw:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let seed:=texActualSelectedFullStartupOuterSeed k K entry
    let full:=texActualR6CleanStampedFullStartupMaterial D hg raw
    let gr:=texEpochRecordGuidePos hg
    before=(run full seed t).tapeB →
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hbody hret (after z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hbody hret (before z)) →
    ∀ z,
      texActualSharedUnitTokenMaterial hret gr (after z)=texActualSharedUnitTokenMaterial hret gr (entry.tapeB z) ∧
      rulerLowBit (texHeaderFlags hbody (unitRulerOld hret (stationarySlotOld gr (after z))))=
        rulerLowBit (texHeaderFlags hbody (unitRulerOld hret (stationarySlotOld gr (entry.tapeB z)))) ∧
      rulerHighBit (texHeaderFlags hbody (unitRulerOld hret (stationarySlotOld gr (after z))))=
        rulerHighBit (texHeaderFlags hbody (unitRulerOld hret (stationarySlotOld gr (entry.tapeB z)))) := by
  intro base raw seed full gr beforeEq heldFields z
  let rawSeed:=texActualSelectedOuterStartupProject hg seed
  let old:=run (texActualSelectedOuterStartupTable hg raw) seed
  let observe:=texSelectedStartupHeaderDigitsMaterial hbody hret
  have actualRaw:=texSelectedFullStartupRawHeaderEveryPrefixMaterial ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret k K rawSeed t
  have rawHeld : ∀ z,observe ((run raw rawSeed t).tapeB z)=observe (rawSeed.tapeB z) :=actualRaw.2.2.2.2
  have oldProjected:= (texActualSelectedOuterStartupRun hg raw seed t).1
  have oldB : stationarySlotOld gr ((old t).tapeB z)=(run raw rawSeed t).tapeB z :=
    congrArg (fun d : Configuration (texActualSelectedFullStartupRawModeCount k K)
      (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)=>d.tapeB z) oldProjected
  have newB : stationarySlotOld gr ((run full seed t).tapeB z)=stationarySlotOld gr ((old t).tapeB z) :=
    (texActualR6CleanStampedFullStartupProjectionMaterial D hg raw seed t).2.2.2.2.2 z
  have initialRaw : rawSeed.tapeB z=stationarySlotOld gr (entry.tapeB z) :=rfl
  have heldBefore : observe (stationarySlotOld gr (before z))=observe (stationarySlotOld gr (entry.tapeB z)) :=by
    rw [beforeEq,newB,oldB]
    exact (rawHeld z).trans (congrArg observe initialRaw)
  have localObs : texRefinedActualLocalHeaderObservation hbody hret (stationarySlotOld gr (after z))=
      texRefinedActualLocalHeaderObservation hbody hret (stationarySlotOld gr (before z)) :=
    congrArg (fun v=>v.2.1) (heldFields z)
  have digits : observe (stationarySlotOld gr (after z))=observe (stationarySlotOld gr (before z)) :=
    congrArg₂ (unitRulerPack (by decide : 0<4)) (congrArg (fun v=>v.2.1) localObs) (congrArg Prod.fst localObs)
  obtain ⟨flags,token⟩:=texSelectedStartupHeaderDigitsReadbackMaterial hbody hret
    (stationarySlotOld gr (after z)) (stationarySlotOld gr (entry.tapeB z)) (digits.trans heldBefore)
  exact ⟨congrArg (fun v=>decide (v=(1:Fin 4))) token,congrArg rulerLowBit flags,congrArg rulerHighBit flags⟩

end TwoTapes.Physical.Preparation
