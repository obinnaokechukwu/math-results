module
public import WindowTexActualR6EnlargedCleanGuidedFullStartupProjectionMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The new selected startup's actual authored W guide row
has its exact fields at the genuine produced block. A
non-placement, non-deposit row preserves guide payload at
a clean singleton endpoint. In particular the old stale
conjunction cleaner cannot erase either independent new W
marker. The actual raw writer and movement remain as in
the new startup projection theorem. -/
theorem texActualR6EnlargedCleanGuidedStartupRowFieldsMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool) (i : Fin q) (x : Fin (2*a))
    (y : Fin (TexEpochRecordGuideSize g*b)) :
    let rawA:=texActualSelectedOuterAOldTable raw
    let row:=rawA i x (stationarySlotOld (texEpochRecordGuidePos hg) y)
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    let w:=(T i x y).writeB
    (∀ j,texActualEnlargedPlacementProducedBlockMaterial 146 blocks row.state=some j →
      texEpochRecordLeftRead hg w=(decide (j=0)&&shortLow x) ∧
      (∀ l,texEpochLaneGuideRead D hg w l=(decide (l=Fin.last k)&&(decide (j=6)&&shortLow x))) ∧
      texEpochMirrorHighMarker D hg w=false) ∧
    (texActualEnlargedPlacementProducedBlockMaterial 146 blocks row.state=none →
      texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) i row.state=false →
      texEpochMirrorHighMarker D hg y=false →
      stationarySlotPayload (texEpochRecordGuidePos hg) w=stationarySlotPayload (texEpochRecordGuidePos hg) y ∧
      texEpochRecordLeftRead hg w=texEpochRecordLeftRead hg y ∧
      ∀ l,texEpochLaneGuideRead D hg w l=texEpochLaneGuideRead D hg y l) := by
  intro rawA row T w
  let G:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) rawA
  let gRow:=G i x y
  let clean:=texActualStartupMirrorCleanStampTableMaterial D hg rawA
    (texActualSelectedMirrorDepositBase blocks) (texActualSelectedMirrorPreClearModeMaterial blocks)
  let old:=clean i x y
  have rowState : old.state=row.state := by
    unfold old clean texActualStartupMirrorCleanStampTableMaterial
    rfl
  have oldRawPayload : stationarySlotPayload (texEpochRecordGuidePos hg) gRow.writeB=
      stationarySlotPayload (texEpochRecordGuidePos hg) y := by
    unfold gRow G texOriginalFixedGuidePlaneOldTable
    dsimp only
    exact stationarySlotPayload_word (texEpochRecordGuidePos hg) _ _
  have oldMarker : texEpochMirrorHighMarker D hg gRow.writeB=texEpochMirrorHighMarker D hg y := by
    unfold texEpochMirrorHighMarker texEpochRecordLeftRead texEpochLaneGuideRead texEpochRecordGuideRead
    rw [oldRawPayload]
  refine ⟨?_,?_⟩
  · intro j atBlock
    have eq : w=texActualEnlargedLocalGuidePutMaterial D hg old.writeB
        (decide (j=0)&&shortLow x) (decide (j=6)&&shortLow x) := by
      unfold w T texActualR6EnlargedCleanGuidedFullStartupMaterial texActualEnlargedPlacementLocalGuideTableMaterial
      change (match texActualEnlargedPlacementProducedBlockMaterial 146 blocks old.state with
        | none=>old
        | some l=>⟨old.state,old.writeA,texActualEnlargedLocalGuidePutMaterial D hg old.writeB
          (decide (l=0)&&shortLow x) (decide (l=6)&&shortLow x),old.moveA,old.moveB⟩).writeB=_
      rw [rowState,atBlock]
    rw [eq]
    have fields:=texActualEnlargedLocalGuidePutFieldsMaterial D hg old.writeB
      (decide (j=0)&&shortLow x) (decide (j=6)&&shortLow x)
    refine ⟨fields.1,fields.2.1,fields.2.2.2.trans ?_⟩
    by_cases zero : j=0
    · simp [zero]
    · simp [zero]
  · intro noBlock noDeposit fresh
    have eq : w=old.writeB := by
      unfold w T texActualR6EnlargedCleanGuidedFullStartupMaterial texActualEnlargedPlacementLocalGuideTableMaterial
      change (match texActualEnlargedPlacementProducedBlockMaterial 146 blocks old.state with
        | none=>old
        | some j=>⟨old.state,old.writeA,texActualEnlargedLocalGuidePutMaterial D hg old.writeB
          (decide (j=0)&&shortLow x) (decide (j=6)&&shortLow x),old.moveA,old.moveB⟩).writeB=_
      rw [rowState,noBlock]
    have noErase : texEpochMirrorHighMarker D hg gRow.writeB=false := oldMarker.trans fresh
    have same : old.writeB=gRow.writeB := by
      unfold old clean texActualStartupMirrorCleanStampTableMaterial
      change (if texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) i row.state
        then texEpochMirrorHighStamp D hg gRow.writeB (decide (row.state.val=texActualSelectedMirrorDepositBase blocks+1))
        else if texActualSelectedMirrorPreClearModeMaterial blocks row.state
          then texEpochTemporaryMirrorEraseMaterial D hg gRow.writeB else gRow.writeB)=_
      rw [ite_eq_right (show ¬texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) i row.state=true by simp [noDeposit])]
      by_cases pre : texActualSelectedMirrorPreClearModeMaterial blocks row.state=true
      · rw [ite_eq_left pre]
        unfold texEpochTemporaryMirrorEraseMaterial
        rw [ite_eq_right (show ¬texEpochMirrorHighMarker D hg gRow.writeB=true by simp [noErase])]
      · rw [ite_eq_right pre]
    rw [eq,same]
    refine ⟨oldRawPayload,?_,?_⟩
    · unfold texEpochRecordLeftRead
      rw [oldRawPayload]
    · intro l
      unfold texEpochLaneGuideRead texEpochRecordGuideRead
      rw [oldRawPayload]

end TwoTapes.Physical.Preparation
