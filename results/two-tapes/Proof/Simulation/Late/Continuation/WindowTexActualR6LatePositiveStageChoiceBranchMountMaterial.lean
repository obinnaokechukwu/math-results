module
public import WindowTexActualR6LateRangeTwoMountedStageChoiceMaterial
public import WindowTexActualR6LateRangeTwoMountedBranchesMaterial
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual positive late sibling: the true stage→choice receipt and
the true positive measured local branch share one fixed S and one
splice seed. The branch start is a view of the actual stage result,
not an independently supplied configuration. -/
theorem texActualR6LatePositiveStageChoiceBranchMountMaterial {q Q a b:Nat}
    (W:TexActualR6CoreWidthsMaterial) (C:TexActualR6LateRangeTwoBanksMaterial W a b)
    (high:Fin a→Bool) (choiceRows:C.choose=texActualLateDirectStagedChoiceTableMaterial high)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial q W 2 loc
      let z:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=texActualR6LateRangeTwoDirectMaterial W C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration (texActualR6LateStageCountMaterial W) a b) (stagePaid branchPaid e:Nat) (pos:0<e)
    (early:∀ t<stagePaid,(run C.stages c t).state.val≠15+11*W.lanes)
    (hit:(run C.stages c stagePaid).state.val=15+11*W.lanes)
    (ownsA ownsB:Int→Prop)
    (stageVisits:∀ t≤stagePaid,ownsA (run C.stages c t).headA ∧ ownsB (run C.stages c t).headB)
    (chart:∀ i<2^e,high ((run C.stages c stagePaid).tapeA ((run C.stages c stagePaid).headA+Int.ofNat i))=decide (i+1=2^e))
    (branchEarly:let x:=phaseSpliceView (0:Fin 32) (run C.stages c stagePaid)
      ∀ t<branchPaid,(run C.positive x t).state≠31)
    (branchHit:let x:=phaseSpliceView (0:Fin 32) (run C.stages c stagePaid)
      (run C.positive x branchPaid).state=31)
    (branchVisits:let x:=phaseSpliceView (0:Fin 32) (run C.stages c stagePaid)
      ∀ t≤branchPaid,ownsA (run C.positive x t).headA ∧ ownsB (run C.positive x t).headB) :
    let stageOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 0 (texActualR6LateStageRoomMaterial W)
      (texActualR6LateStageExitMaterial q W) i)
    let branchOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 (texActualR6LateStageCountMaterial W+3)
      (texActualR6LatePositiveRoomMaterial W) (texActualR6LatePositiveExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial stageOut c
    let branchSeed:=phaseSpliceView (0:Fin 32) (run C.stages c stagePaid)
    let total:=stagePaid+1+branchPaid
    let finish:=run S seed total
    finish=texActualMovingRetagCfgMaterial branchOut (run C.positive branchSeed branchPaid) ∧
    (∀ t<total,(run S seed t).state≠zero) ∧
    (∀ t≤total,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    finish.state=lift (texActualR6PreparedModeMaterial q W) := by
  intro stageOut branchOut seed branchSeed total finish
  obtain ⟨_,stageQuiet,stageOwned,stageMode,atape,btape,ha,hb⟩ :=
    texActualR6LateRangeTwoMountedStageChoiceMaterial W C high choiceRows rest lift S zero nonzero covered
      c stagePaid e early hit ownsA ownsB stageVisits chart
  let nextSeed:=texActualMovingRetagCfgMaterial branchOut branchSeed
  have nextMode : nextSeed.state=lift (texActualR6MovingRangeSubModeMaterial q W 2 (texActualR6LateStageCountMaterial W+3)
        (texActualR6LatePositiveRoomMaterial W) (0:Fin 32)) := by
    change branchOut 0=_
    unfold branchOut texActualR6MovingRangeSubRetagMaterial texActualR6LatePositiveExitMaterial
    have away : (0:Fin 32)≠31 := by decide
    rw [ite_eq_right away]
  have st : (run S seed (stagePaid+1)).state=nextSeed.state := by
    have last:e≠0 := Nat.ne_of_gt pos
    have m:=stageMode
    rw [ite_eq_right last] at m
    exact m.trans nextMode.symm
  have a' : (run S seed (stagePaid+1)).tapeA=nextSeed.tapeA := atape
  have b' : (run S seed (stagePaid+1)).tapeB=nextSeed.tapeB := btape
  have ha' : (run S seed (stagePaid+1)).headA=nextSeed.headA := ha
  have hb' : (run S seed (stagePaid+1)).headB=nextSeed.headB := hb
  have seam:run S seed (stagePaid+1)=nextSeed := by
    have eta (x:Configuration Q a b) : x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by cases x; rfl
    rw [eta (run S seed (stagePaid+1)),eta nextSeed,st,a',b',ha',hb']
  obtain ⟨replay,quiet,mode,visits⟩ := texActualR6LatePositiveMountedPaidMaterial W C rest lift S zero nonzero covered
    branchSeed branchPaid branchEarly branchHit ownsA ownsB branchVisits
  have final : finish=texActualMovingRetagCfgMaterial branchOut (run C.positive branchSeed branchPaid) := by
    change run S seed (stagePaid+1+branchPaid)=_
    rw [texActualMovingRunAddMaterial,seam]
    exact replay branchPaid le_rfl
  refine ⟨final,?_,?_,?_⟩
  · intro t ht
    by_cases first:t<stagePaid+1
    · exact stageQuiet t first
    · have eq:stagePaid+1+(t-(stagePaid+1))=t:=by omega
      have cap:t-(stagePaid+1)<branchPaid:=by dsimp [total] at ht; omega
      rw [←eq,texActualMovingRunAddMaterial,seam]
      exact quiet _ cap
  · intro t ht
    by_cases first:t≤stagePaid+1
    · exact stageOwned t first
    · have eq:stagePaid+1+(t-(stagePaid+1))=t:=by omega
      have cap:t-(stagePaid+1)≤branchPaid:=by dsimp [total] at ht; omega
      rw [←eq,texActualMovingRunAddMaterial,seam]
      exact visits _ cap
  · change (run S seed (stagePaid+1+branchPaid)).state=_
    rw [texActualMovingRunAddMaterial,seam]
    exact mode

end TwoTapes.Physical.Preparation
