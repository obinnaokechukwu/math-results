module
public import WindowTexActualSelectedFullStartupRawTable
public import WindowTexActualSelectedOuterStartupRun

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed selected outer startup on the actual shared physical carrier.
Both overlays are literal packed fields. This is the exact newly
verified raw startup, not a legacy complete-bank mode count. -/
def texActualSelectedFullStartupOuterTable {a b r p g : Nat} (hg : 0<g)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (base : Table 116 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (k K : Nat) :
    Table (texActualSelectedFullStartupRawModeCount k K) (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b) :=
  texActualSelectedOuterStartupTable hg
    (texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K)

def texActualSelectedFullStartupOuterSeed {a b r p g : Nat} (k K : Nat)
    (seed : Configuration 116 (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    Configuration (texActualSelectedFullStartupRawModeCount k K) (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b) :=
  phaseSpliceOldCfg (texFrameSlotsModeCount K) (phaseSpliceOldCfg 8
    (texWidthRepeatableOldView (p:=8) (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed seed))))

private theorem texActualSelectedGenericStartupOuterSeedProject {a b g : Nat} (hg : 0<g) (k K : Nat)
    (seed : Configuration 116 (2*a) (TexEpochRecordGuideSize g*b)) :
    texActualSelectedOuterStartupProject hg
      (phaseSpliceOldCfg (texFrameSlotsModeCount K) (phaseSpliceOldCfg 8
        (texWidthRepeatableOldView (p:=8) (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed seed)))))=
      phaseSpliceOldCfg (texFrameSlotsModeCount K) (phaseSpliceOldCfg 8
        (texWidthRepeatableOldView (p:=8) (texFixedActualOriginalExpandedSeedMaterial k
          (texFixedActualOriginalRefinedFin146Seed (texActualSelectedOuterStartupProject hg seed))))) := by
  rfl

theorem texActualSelectedFullStartupOuterSeedProject {a b r p g : Nat} (hg : 0<g) (k K : Nat)
    (seed : Configuration 116 (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    texActualSelectedOuterStartupProject hg (texActualSelectedFullStartupOuterSeed k K seed)=
      texActualSelectedFullStartupRawSeed k K (texActualSelectedOuterStartupProject hg seed) := by
  exact texActualSelectedGenericStartupOuterSeedProject hg k K seed

theorem texActualSelectedFullStartupOuterRun {a b r p g : Nat} (hg : 0<g)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (base : Table 116 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (k K : Nat)
    (seed : Configuration 116 (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let R:=run (texActualSelectedFullStartupOuterTable hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K)
      (texActualSelectedFullStartupOuterSeed k K seed)
    let Q:=run (texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K)
      (texActualSelectedFullStartupRawSeed k K (texActualSelectedOuterStartupProject hg seed))
    ∀ t, texActualSelectedOuterStartupProject hg (R t)=Q t ∧
      (∀ z,stationarySlotPayload (by decide : 0<2) ((R t).tapeA z)=stationarySlotPayload (by decide : 0<2) (seed.tapeA z)) ∧
      (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (seed.tapeB z)) := by
  intro R Q t
  have same := texActualSelectedOuterStartupRun hg
    (texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K)
    (texActualSelectedFullStartupOuterSeed k K seed) t
  have projected := texActualSelectedFullStartupOuterSeedProject hg k K seed
  refine ⟨?_,same.2.1,same.2.2⟩
  exact same.1.trans (congrArg (fun c=>run (texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K) c t) projected)

end TwoTapes.Physical.Preparation
