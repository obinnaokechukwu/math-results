module
public import WindowTexActualR6FirstDirectIngressBankMaterial
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Named independent physical RecordLeft observer, with the
actual selected finite ingress table left opaque. The full local
run and exact stage/choice/branch clock are the literal ones. -/
def TexActualFirstIngressRecordLeftOutcomeMaterial {k a b r : Nat}
    (hg : 0<r) (C : TexActualR6FirstDirectFixedBanksMaterial k a (TexEpochRecordGuideSize r*b))
    (seed : Configuration (texActualR6FirstDirectStageModeCountMaterial k) a (TexEpochRecordGuideSize r*b))
    (stagePaid localPaid e m : Nat) (Bc : Int) : Prop :=
  ∀ i≤4*m,texEpochRecordLeftRead hg ((run (texActualR6FirstDirectFixedIngressTableMaterial C)
    (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 seed))) (stagePaid+1+localPaid)).tapeB
    ((Bc+Int.ofNat e)+Int.ofNat i))=decide (i=0)

theorem texActualFirstIngressRecordLeftOutcomeReadMaterial {k a b r : Nat}
    (hg : 0<r) (C : TexActualR6FirstDirectFixedBanksMaterial k a (TexEpochRecordGuideSize r*b))
    (seed : Configuration (texActualR6FirstDirectStageModeCountMaterial k) a (TexEpochRecordGuideSize r*b))
    (stagePaid localPaid e m : Nat) (Bc : Int)
    (actual : TexActualFirstIngressRecordLeftOutcomeMaterial hg C seed stagePaid localPaid e m Bc) :
    ∀ i≤4*m,texEpochRecordLeftRead hg ((run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 seed))) (stagePaid+1+localPaid)).tapeB
      ((Bc+Int.ofNat e)+Int.ofNat i))=decide (i=0) :=actual

end TwoTapes.Physical.Preparation
