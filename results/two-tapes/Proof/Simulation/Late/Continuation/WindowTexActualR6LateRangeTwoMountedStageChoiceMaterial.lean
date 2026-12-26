module
public import WindowTexActualR6LateRangeTwoRowsMaterial
public import WindowTexActualLateDirectStagedChoiceMaterial
public import WindowTexActualR6MountedMovingRangeSubBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual local stage measured endpoint is the physical choice
seed in the very same fixed S. One paid choice row reads the
retained short high; no separate launch tick or supplied branch
outcome. The stage receipt is supplied by the actual current
stage theorem, not an assumed completed global execution. -/
theorem texActualR6LateRangeTwoMountedStageChoiceMaterial {q Q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6LateRangeTwoBanksMaterial W a b) (high:Fin a→Bool)
    (choiceRows:C.choose=texActualLateDirectStagedChoiceTableMaterial high)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial q W 2 loc
      let z:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=texActualR6LateRangeTwoDirectMaterial W C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration (texActualR6LateStageCountMaterial W) a b) (paid:Nat) (ep:Nat)
    (early:∀ t<paid,(run C.stages c t).state.val≠15+11*W.lanes)
    (hit:(run C.stages c paid).state.val=15+11*W.lanes)
    (ownsA ownsB:Int→Prop) (visits:∀ t≤paid,ownsA (run C.stages c t).headA ∧ ownsB (run C.stages c t).headB)
    (chart:∀ i<2^ep,high ((run C.stages c paid).tapeA ((run C.stages c paid).headA+Int.ofNat i))=decide (i+1=2^ep)) :
    let stageOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 0 (texActualR6LateStageRoomMaterial W)
      (texActualR6LateStageExitMaterial q W) i)
    let choiceOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 (texActualR6LateStageCountMaterial W)
      (texActualR6LateChoiceRoomMaterial W) (texActualR6LateChoiceExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial stageOut c
    let x:=phaseSpliceView (0:Fin 3) (run C.stages c paid)
    let y:=run C.choose x 1
    let finish:=run S seed (paid+1)
    finish=texActualMovingRetagCfgMaterial choiceOut y ∧
    (∀ t<paid+1,(run S seed t).state≠zero) ∧
    (∀ t≤paid+1,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    finish.state=(if ep=0 then lift (texActualR6MovingRangeSubModeMaterial q W 2 (texActualR6LateStageCountMaterial W+3+32)
        (texActualR6LateZeroRoomMaterial W) (0:Fin 10))
      else lift (texActualR6MovingRangeSubModeMaterial q W 2 (texActualR6LateStageCountMaterial W+3)
        (texActualR6LatePositiveRoomMaterial W) (0:Fin 32))) ∧
    finish.tapeA=x.tapeA ∧ finish.tapeB=x.tapeB ∧ finish.headA=x.headA ∧ finish.headB=x.headB := by
  intro stageOut choiceOut seed x y finish
  have stageEarly (t:Nat) (ht:t<paid) : texActualR6LateStageExitMaterial q W (run C.stages c t).state=none := by
    unfold texActualR6LateStageExitMaterial
    rw [ite_eq_right (early t ht)]
  obtain ⟨stageReplay,stageQuiet⟩ := texActualR6MountedMovingRangeSubBankMaterial W 2 0
    (texActualR6LateStageRoomMaterial W) C.stages (texActualR6LateStageExitMaterial q W)
    (texActualR6LateRangeTwoDirectMaterial W C rest) lift S zero nonzero covered
    (texActualR6LateStageExactRowMaterial W C rest) c paid stageEarly
  have choiceEarly (t:Nat) (ht:t<1) : texActualR6LateChoiceExitMaterial q W (run C.choose x t).state=none := by
    have eq:t=0:=by omega
    subst t
    change texActualR6LateChoiceExitMaterial q W 0=none
    unfold texActualR6LateChoiceExitMaterial
    have one : (0:Fin 3)≠1 := by decide
    have two : (0:Fin 3)≠2 := by decide
    rw [ite_eq_right one,ite_eq_right two]
  obtain ⟨choiceReplay,choiceQuiet⟩ := texActualR6MountedMovingRangeSubBankMaterial W 2
    (texActualR6LateStageCountMaterial W) (texActualR6LateChoiceRoomMaterial W) C.choose
    (texActualR6LateChoiceExitMaterial q W) (texActualR6LateRangeTwoDirectMaterial W C rest)
    lift S zero nonzero covered (texActualR6LateChoiceExactRowMaterial W C rest) x 1 choiceEarly
  let nextSeed:=texActualMovingRetagCfgMaterial choiceOut x
  have modeEq : stageOut (run C.stages c paid).state=choiceOut (0:Fin 3) := by
    unfold stageOut choiceOut texActualR6MovingRangeSubRetagMaterial
    unfold texActualR6LateStageExitMaterial texActualR6LateChoiceExitMaterial
    rw [ite_eq_left hit]
    rfl
  have seam:run S seed paid=nextSeed := by
    have h:=stageReplay paid le_rfl
    change run S seed paid=texActualMovingRetagCfgMaterial stageOut (run C.stages c paid) at h
    rw [h]
    unfold nextSeed texActualMovingRetagCfgMaterial
    change (⟨stageOut (run C.stages c paid).state,(run C.stages c paid).tapeA,(run C.stages c paid).tapeB,
      (run C.stages c paid).headA,(run C.stages c paid).headB⟩:Configuration Q a b)=
      ⟨choiceOut 0,(run C.stages c paid).tapeA,(run C.stages c paid).tapeB,
      (run C.stages c paid).headA,(run C.stages c paid).headB⟩
    rw [modeEq]
  have finishEq:finish=texActualMovingRetagCfgMaterial choiceOut y := by
    change run S seed (paid+1)=_
    rw [texActualMovingRunAddMaterial,seam]
    exact choiceReplay 1 le_rfl
  have read : y=⟨if ep=0 then 1 else 2,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by
    change run C.choose x 1=_
    rw [choiceRows]
    exact texActualLateDirectStagedChoiceMeasuredMaterial high x rfl ep chart
  refine ⟨finishEq,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases before:t<paid
    · exact stageQuiet t before
    · have eq:t=paid:=by omega
      subst t
      rw [seam]
      exact choiceQuiet 0 (by decide)
  · intro t ht
    by_cases before:t≤paid
    · rw [stageReplay t before]
      exact visits t before
    · have eq:t=paid+1:=by omega
      rw [eq]
      change ownsA finish.headA ∧ ownsB finish.headB
      rw [finishEq,read]
      exact visits paid le_rfl
  · rw [finishEq,read]
    change choiceOut (if ep=0 then 1 else 2)=_
    by_cases h:ep=0
    · rw [ite_eq_left h,ite_eq_left h]
      unfold choiceOut texActualR6MovingRangeSubRetagMaterial texActualR6LateChoiceExitMaterial
      rw [ite_eq_left rfl]
    · rw [ite_eq_right h,ite_eq_right h]
      have one:(2:Fin 3)≠1:=by decide
      unfold choiceOut texActualR6MovingRangeSubRetagMaterial texActualR6LateChoiceExitMaterial
      rw [ite_eq_right one,ite_eq_left rfl]
  · rw [finishEq,read]; rfl
  · rw [finishEq,read]; rfl
  · rw [finishEq,read]; rfl
  · rw [finishEq,read]; rfl

end TwoTapes.Physical.Preparation
