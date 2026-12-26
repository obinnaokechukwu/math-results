module
public import WindowTexActualR6EnlargedCleanGuidedStartupRowFieldsMaterial
public import WindowTexActualStartupMirrorCleanStampRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A real non-placement, non-deposit row of the chosen enlarged startup
preserves independent RecordLeft even when preclear erases a stale
temporary mirror conjunction. Only the extra lane flag is cleared. -/
theorem texActualEnlargedStartupNonAuthorRecordLeftMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool) (i : Fin q) (x : Fin (2*a))
    (y : Fin (TexEpochRecordGuideSize g*b)) :
    let rawA:=texActualSelectedOuterAOldTable raw
    let row:=rawA i x (stationarySlotOld (texEpochRecordGuidePos hg) y)
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    texActualEnlargedPlacementProducedBlockMaterial 146 blocks row.state=none →
    texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) i row.state=false →
    texEpochRecordLeftRead hg (T i x y).writeB=texEpochRecordLeftRead hg y :=by
  intro rawA row T noBlock noDeposit
  let G:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) rawA
  let gRow:=G i x y
  let clean:=texActualStartupMirrorCleanStampTableMaterial D hg rawA
    (texActualSelectedMirrorDepositBase blocks) (texActualSelectedMirrorPreClearModeMaterial blocks)
  let old:=clean i x y
  have rowState : old.state=row.state :=by unfold old clean texActualStartupMirrorCleanStampTableMaterial; rfl
  have oldPayload : stationarySlotPayload (texEpochRecordGuidePos hg) gRow.writeB=
      stationarySlotPayload (texEpochRecordGuidePos hg) y :=by
    unfold gRow G texOriginalFixedGuidePlaneOldTable
    dsimp only
    exact stationarySlotPayload_word (texEpochRecordGuidePos hg) _ _
  have baseLeft : texEpochRecordLeftRead hg gRow.writeB=texEpochRecordLeftRead hg y :=by
    unfold texEpochRecordLeftRead
    rw [oldPayload]
  have eq : (T i x y).writeB=old.writeB :=by
    unfold T texActualR6EnlargedCleanGuidedFullStartupMaterial texActualEnlargedPlacementLocalGuideTableMaterial
    change (match texActualEnlargedPlacementProducedBlockMaterial 146 blocks old.state with
      | none=>old
      | some j=>⟨old.state,old.writeA,texActualEnlargedLocalGuidePutMaterial D hg old.writeB
        (decide (j=0)&&shortLow x) (decide (j=6)&&shortLow x),old.moveA,old.moveB⟩).writeB=_
    rw [rowState,noBlock]
  rw [eq]
  unfold old clean texActualStartupMirrorCleanStampTableMaterial
  change texEpochRecordLeftRead hg (if texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) i row.state
    then texEpochMirrorHighStamp D hg gRow.writeB (decide (row.state.val=texActualSelectedMirrorDepositBase blocks+1))
    else if texActualSelectedMirrorPreClearModeMaterial blocks row.state then texEpochTemporaryMirrorEraseMaterial D hg gRow.writeB else gRow.writeB)=_
  rw [ite_eq_right (show ¬texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) i row.state=true by simp [noDeposit])]
  by_cases pre : texActualSelectedMirrorPreClearModeMaterial blocks row.state=true
  · rw [ite_eq_left pre]
    exact (texEpochTemporaryMirrorEraseFieldsMaterial D hg gRow.writeB).2.1.trans baseLeft
  · rw [ite_eq_right pre]
    exact baseLeft

/-- The actual enlarged startup preserves independent RecordLeft at every
paid prefix in an interval not visited by the two actual author-row
families. The exclusion is expressed on real produced finite mode and
scanned physical address, not guessed from final pose. The separate
native chronology supplies it for the original stationary D interval. -/
theorem texActualEnlargedStartupRecordLeftEveryPrefixMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool)
    (seed : Configuration q (2*a) (TexEpochRecordGuideSize g*b)) (paid : Nat)
    (low high : Int) :
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    let R:=run T seed
    (∀ t<paid,let x:=R t
      let row:=texActualSelectedOuterAOldTable raw x.state (x.tapeA x.headA) (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB x.headB))
      (∀ j,texActualEnlargedPlacementProducedBlockMaterial 146 blocks row.state=some j → x.headB<low ∨ high<x.headB) ∧
      (texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) x.state row.state=true → x.headB<low ∨ high<x.headB)) →
    ∀ t≤paid,∀ z,low≤z → z≤high →
      texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (seed.tapeB z) :=by
  intro T R excludes t
  induction t with
  | zero => intro _ z _ _; rfl
  | succ t ih =>
    intro ht z lo hi
    have prev : t≤paid :=by omega
    let x:=R t
    let row:=texActualSelectedOuterAOldTable raw x.state (x.tapeA x.headA) (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB x.headB))
    change texEpochRecordLeftRead hg (overwrite x.tapeB x.headB (T x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeB z)=_
    by_cases here : z=x.headB
    · have measured:=excludes t (by omega)
      have noBlock : texActualEnlargedPlacementProducedBlockMaterial 146 blocks row.state=none :=by
        cases h:texActualEnlargedPlacementProducedBlockMaterial 146 blocks row.state with
        | none=>rfl
        | some j=>
          have off : x.headB<low ∨ high<x.headB:=measured.1 j h
          rw [←here] at off
          omega
      have noDeposit : texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) x.state row.state=false :=by
        cases h:texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) x.state row.state with
        | false=>rfl
        | true=>
          have off : x.headB<low ∨ high<x.headB:=measured.2 h
          rw [←here] at off
          omega
      have keep:=texActualEnlargedStartupNonAuthorRecordLeftMaterial D hg blocks raw shortLow x.state (x.tapeA x.headA) (x.tapeB x.headB)
        noBlock noDeposit
      rw [overwrite,ite_eq_left here,keep,←here]
      exact ih prev z lo hi
    · rw [overwrite,ite_eq_right here]
      exact ih prev z lo hi

end TwoTapes.Physical.Preparation
