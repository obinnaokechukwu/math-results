module
public import WindowTexActualR6LatePositiveStageChoiceBranchMountMaterial
public import WindowTexActualLateProjectedRowRunCustodyMaterial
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
theorem texActualR6LatePositiveStageChoiceBranchMountedPrefixFieldsMaterial {q Q a b:Nat} {α:Type}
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
      ∀ t≤branchPaid,ownsA (run C.positive x t).headA ∧ ownsB (run C.positive x t).headB)
    (obs:Fin a→α) (cutoff:Int)
    (stageRows:∀ q x y,obs (C.stages q x y).writeA=obs x ∧ (C.stages q x y).writeB=y)
    (branchRows:∀ q x y,obs (C.positive q x y).writeA=obs x)
    (branchB:let x:=phaseSpliceView (0:Fin 32) (run C.stages c stagePaid)
      ∀ t≤branchPaid,∀ z,z<cutoff → (run C.positive x t).tapeB z=x.tapeB z)
    (nonreturn:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),
      lift (texActualR6CoreModeMaterial q W 2 loc)≠lift (texActualR6ReturnedModeMaterial q W)) :
    let stageOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 0 (texActualR6LateStageRoomMaterial W)
      (texActualR6LateStageExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial stageOut c
    let total:=stagePaid+1+branchPaid
    (∀ t≤total,(∀ z,obs ((run S seed t).tapeA z)=obs (seed.tapeA z)) ∧
        ∀ z,z<cutoff → (run S seed t).tapeB z=seed.tapeB z) ∧
    (∀ t<total,(run S seed t).state≠lift (texActualR6ReturnedModeMaterial q W)) := by
  intro stageOut seed total
  let branchOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 (texActualR6LateStageCountMaterial W+3)
    (texActualR6LatePositiveRoomMaterial W) (texActualR6LatePositiveExitMaterial q W) i)
  let branchSeed:=phaseSpliceView (0:Fin 32) (run C.stages c stagePaid)
  obtain ⟨_,_stageQuiet,_stageOwned,stageMode,atape,btape,ha,hb⟩ :=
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
  obtain ⟨replay,_quiet,_mode,_visits⟩ := texActualR6LatePositiveMountedPaidMaterial W C rest lift S zero nonzero covered
    branchSeed branchPaid branchEarly branchHit ownsA ownsB branchVisits
  have stageEarly (t:Nat)(ht:t<stagePaid):texActualR6LateStageExitMaterial q W (run C.stages c t).state=none := by
    unfold texActualR6LateStageExitMaterial
    rw [ite_eq_right (early t ht)]
  obtain ⟨stageReplay,_stageRawQuiet⟩:=
    texActualR6MountedMovingRangeSubBankMaterial W 2 0 (texActualR6LateStageRoomMaterial W) C.stages
      (texActualR6LateStageExitMaterial q W) (texActualR6LateRangeTwoDirectMaterial W C rest) lift S zero nonzero covered
      (texActualR6LateStageExactRowMaterial W C rest) c stagePaid stageEarly
  have stageHeld:=texActualLateProjectedRowRunCustodyMaterial C.stages obs id stageRows c
  have branchAHeld:=texActualLateProjectedRowRunCustodyMaterial C.positive obs (fun _=>())
    (fun q x y=>⟨branchRows q x y,rfl⟩) branchSeed
  have proper:=texActualR6LatePositiveStageChoiceBranchMountMaterial W C high choiceRows rest lift S
    (lift (texActualR6ReturnedModeMaterial q W)) nonreturn covered c stagePaid branchPaid e pos early hit
    ownsA ownsB stageVisits chart branchEarly branchHit branchVisits
  refine ⟨?_,proper.2.1⟩
  intro t ht
  by_cases before:t≤stagePaid
  · have same:run S seed t=texActualMovingRetagCfgMaterial stageOut (run C.stages c t):=stageReplay t before
    rw [same]
    exact ⟨(stageHeld t).1,fun z _=>(stageHeld t).2 z⟩
  · let d:=t-(stagePaid+1)
    have date:stagePaid+1+d=t:=by dsimp [d]; omega
    have cap:d≤branchPaid:=by dsimp [total] at ht; dsimp [d]; omega
    have same:run S seed t=texActualMovingRetagCfgMaterial branchOut (run C.positive branchSeed d) := by
      rw [←date,texActualMovingRunAddMaterial,seam]
      exact replay d cap
    rw [same]
    exact ⟨fun z=>((branchAHeld d).1 z).trans ((stageHeld stagePaid).1 z),
      fun z below=>(branchB d cap z below).trans ((stageHeld stagePaid).2 z)⟩

end TwoTapes.Physical.Preparation
