module
public import WindowTexActualR6EnlargedCleanGuidedStartupRowFieldsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Row field readback stated directly at the real paid
step's produced mode, so a measured raw/outer projection
can supply the producer events without reconstructing a
different finite configuration. -/
theorem texActualR6EnlargedCleanGuidedStartupPaidStepFieldsMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool)
    (c : Configuration q (2*a) (TexEpochRecordGuideSize g*b)) :
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    let x:=c.tapeA c.headA
    let y:=c.tapeB c.headB
    let out:=step T c
    let w:=out.tapeB c.headB
    (∀ j,texActualEnlargedPlacementProducedBlockMaterial 146 blocks out.state=some j →
      texEpochRecordLeftRead hg w=(decide (j=0)&&shortLow x) ∧
      (∀ l,texEpochLaneGuideRead D hg w l=(decide (l=Fin.last k)&&(decide (j=6)&&shortLow x))) ∧
      texEpochMirrorHighMarker D hg w=false) ∧
    (texActualEnlargedPlacementProducedBlockMaterial 146 blocks out.state=none →
      texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) c.state out.state=false →
      texEpochMirrorHighMarker D hg y=false →
      stationarySlotPayload (texEpochRecordGuidePos hg) w=stationarySlotPayload (texEpochRecordGuidePos hg) y ∧
      texEpochRecordLeftRead hg w=texEpochRecordLeftRead hg y ∧
      ∀ l,texEpochLaneGuideRead D hg w l=texEpochLaneGuideRead D hg y l) ∧
    (∀ z,z≠c.headB → out.tapeB z=c.tapeB z) := by
  intro T x y out w
  let rawA:=texActualSelectedOuterAOldTable raw
  let clean:=texActualStartupMirrorCleanStampTableMaterial D hg rawA
    (texActualSelectedMirrorDepositBase blocks) (texActualSelectedMirrorPreClearModeMaterial blocks)
  have cleanRows : TexEpochGuideRowsProject hg rawA clean :=
    texActualStartupMirrorCleanStampProjectsMaterial D hg rawA (texActualSelectedMirrorDepositBase blocks)
      (texActualSelectedMirrorPreClearModeMaterial blocks)
  have rows : TexEpochGuideRowsProject hg rawA T :=
    texActualEnlargedPlacementLocalGuideRowsProjectMaterial D hg 146 blocks shortLow rawA clean cleanRows
  have state : (rawA c.state x (stationarySlotOld (texEpochRecordGuidePos hg) y)).state=out.state :=
    congrArg (fun row : Instruction q (2*a) b=>row.state) (rows c.state x y)
  have write : w=(T c.state x y).writeB := by
    change overwrite c.tapeB c.headB (T c.state x y).writeB c.headB=_
    simp only [overwrite,ite_true]
  have fields:=texActualR6EnlargedCleanGuidedStartupRowFieldsMaterial D hg blocks raw shortLow c.state x y
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [write]
    apply fields.1 j
    rw [state]
    exact hj
  · intro no dep cleanCell
    rw [write]
    apply fields.2
    · rw [state]
      exact no
    · rw [state]
      exact dep
    · exact cleanCell
  · intro z hz
    change overwrite c.tapeB c.headB (T c.state x y).writeB z=c.tapeB z
    rw [overwrite,ite_eq_right hz]

end TwoTapes.Physical.Preparation
