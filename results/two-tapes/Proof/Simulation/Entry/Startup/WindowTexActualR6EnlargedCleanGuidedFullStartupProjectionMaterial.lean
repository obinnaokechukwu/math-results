module
public import WindowTexActualEnlargedPlacementLocalGuideRowsMaterial
public import WindowTexActualR6CleanStampedFullStartupProjectionMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- New fixed selected full startup with separate logical k
and physical reserving blocks. Genuine original clean-stamp
selector is instantiated at physical blocks; the paid placement
producer overlay authors actual local W guides. No old outer
whole-table identity, modes or elapsed ticks are asserted. -/
def texActualR6EnlargedCleanGuidedFullStartupMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool) :
    Table q (2*a) (TexEpochRecordGuideSize g*b) :=
  let rawA:=texActualSelectedOuterAOldTable raw
  let clean:=texActualStartupMirrorCleanStampTableMaterial D hg rawA
    (texActualSelectedMirrorDepositBase blocks) (texActualSelectedMirrorPreClearModeMaterial blocks)
  texActualEnlargedPlacementLocalGuideTableMaterial D hg 146 blocks shortLow clean

/-- Same raw original execution at every physical paid time,
including all A words, both heads and finite control. The new
outer B differs by real authored W guides, and no whole-P
equivalence to the old compact program is claimed. -/
theorem texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool)
    (seed : Configuration q (2*a) (TexEpochRecordGuideSize g*b)) :
    let old:=run (texActualSelectedOuterStartupTable hg raw) seed
    let actual:=run (texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow) seed
    ∀ t,texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) (actual t)=
        texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) (old t) ∧
      (actual t).state=(old t).state ∧ (actual t).tapeA=(old t).tapeA ∧
      (actual t).headA=(old t).headA ∧ (actual t).headB=(old t).headB ∧
      ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((actual t).tapeB z)=
        stationarySlotOld (texEpochRecordGuidePos hg) ((old t).tapeB z) := by
  intro old actual t
  let gr:=texEpochRecordGuidePos hg
  let rawA:=texActualSelectedOuterAOldTable raw
  let clean:=texActualStartupMirrorCleanStampTableMaterial D hg rawA
    (texActualSelectedMirrorDepositBase blocks) (texActualSelectedMirrorPreClearModeMaterial blocks)
  have cleanRows : TexEpochGuideRowsProject hg rawA clean :=
    texActualStartupMirrorCleanStampProjectsMaterial D hg rawA (texActualSelectedMirrorDepositBase blocks)
      (texActualSelectedMirrorPreClearModeMaterial blocks)
  have newEq : texOriginalFixedGuidePlaneOldProject gr (actual t)=
      run rawA (texOriginalFixedGuidePlaneOldProject gr seed) t :=
    texActualEnlargedPlacementLocalGuideProjectedRunMaterial D hg 146 blocks shortLow rawA clean cleanRows seed t
  have oldEq : texOriginalFixedGuidePlaneOldProject gr (old t)=
      run rawA (texOriginalFixedGuidePlaneOldProject gr seed) t := by
    change texOriginalFixedGuidePlaneOldProject gr (run (texOriginalFixedGuidePlaneOldTable gr rawA) seed t)=_
    exact (texOriginalFixedGuidePlaneOldRun gr rawA seed t).1
  have both:=newEq.trans oldEq.symm
  exact ⟨both,congrArg (fun c : Configuration q (2*a) b=>c.state) both,
    congrArg (fun c : Configuration q (2*a) b=>c.tapeA) both,
    congrArg (fun c : Configuration q (2*a) b=>c.headA) both,
    congrArg (fun c : Configuration q (2*a) b=>c.headB) both,
    fun z=>congrArg (fun c=>c.tapeB z) both⟩

/-- Initial fixed allocator first hit is retained at exactly
the same physically measured raw cut, on the new table. -/
theorem texActualR6EnlargedCleanGuidedFullStartupFirstStopMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool)
    (seed : Configuration q (2*a) (TexEpochRecordGuideSize g*b)) (stop : Fin q) (cut : Nat) :
    let old:=run (texActualSelectedOuterStartupTable hg raw) seed
    let actual:=run (texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow) seed
    (∀ t<cut,(old t).state≠stop) → (old cut).state=stop →
    (∀ t<cut,(actual t).state≠stop) ∧ (actual cut).state=stop := by
  intro old actual first hit
  have states (t : Nat) : (actual t).state=(old t).state :=
    (texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg blocks raw shortLow seed t).2.1
  refine ⟨?_,(states cut).trans hit⟩
  intro t ht
  rw [states]
  exact first t ht

end TwoTapes.Physical.Preparation
