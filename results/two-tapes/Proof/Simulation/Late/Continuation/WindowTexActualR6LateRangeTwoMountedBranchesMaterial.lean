module
public import WindowTexActualR6LateRangeTwoRowsMaterial
public import WindowTexActualR6MountedMovingRangeSubBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Both true late physical branches mount in the same fixed range2
using exact local row equalities. The supplied local receipt is the
actual measured positive32 or zero10 source; no runtime replacement
table, assumed child outcome, or extra producing tick. -/
theorem texActualR6LatePositiveMountedPaidMaterial {q Q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6LateRangeTwoBanksMaterial W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial q W 2 loc
      let z:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=texActualR6LateRangeTwoDirectMaterial W C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration 32 a b) (paid:Nat)
    (early:∀ t<paid,(run C.positive c t).state≠31)
    (hit:(run C.positive c paid).state=31)
    (ownsA ownsB:Int→Prop)
    (visits:∀ t≤paid,ownsA (run C.positive c t).headA ∧ ownsB (run C.positive c t).headB) :
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 (texActualR6LateStageCountMaterial W+3)
      (texActualR6LatePositiveRoomMaterial W) (texActualR6LatePositiveExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial out c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run C.positive c t)) ∧
    (∀ t<paid,(run S seed t).state≠zero) ∧
    (run S seed paid).state=lift (texActualR6PreparedModeMaterial q W) ∧
    ∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB := by
  intro out seed
  have internal (t:Nat) (ht:t<paid) : texActualR6LatePositiveExitMaterial q W (run C.positive c t).state=none := by
    unfold texActualR6LatePositiveExitMaterial
    rw [ite_eq_right (early t ht)]
  obtain ⟨replay,quiet⟩ := texActualR6MountedMovingRangeSubBankMaterial W 2 (texActualR6LateStageCountMaterial W+3) (texActualR6LatePositiveRoomMaterial W) C.positive
    (texActualR6LatePositiveExitMaterial q W) (texActualR6LateRangeTwoDirectMaterial W C rest)
    lift S zero nonzero covered (texActualR6LatePositiveExactRowMaterial W C rest) c paid internal
  refine ⟨replay,quiet,?_,?_⟩
  · rw [replay paid le_rfl]
    change out (run C.positive c paid).state=_
    rw [hit]
    unfold out texActualR6MovingRangeSubRetagMaterial texActualR6LatePositiveExitMaterial
    rw [ite_eq_left rfl]
  · intro t cap
    rw [replay t cap]
    exact visits t cap

theorem texActualR6LateZeroMountedPaidMaterial {q Q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6LateRangeTwoBanksMaterial W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial q W 2 loc
      let z:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=texActualR6LateRangeTwoDirectMaterial W C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration 10 a b) (paid:Nat)
    (early:∀ t<paid,(run C.zero c t).state≠9)
    (hit:(run C.zero c paid).state=9)
    (ownsA ownsB:Int→Prop)
    (visits:∀ t≤paid,ownsA (run C.zero c t).headA ∧ ownsB (run C.zero c t).headB) :
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 (texActualR6LateStageCountMaterial W+3+32)
      (texActualR6LateZeroRoomMaterial W) (texActualR6LateZeroExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial out c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run C.zero c t)) ∧
    (∀ t<paid,(run S seed t).state≠zero) ∧
    (run S seed paid).state=lift (texActualR6ZeroModeMaterial q W) ∧
    ∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB := by
  intro out seed
  have internal (t:Nat) (ht:t<paid) : texActualR6LateZeroExitMaterial q W (run C.zero c t).state=none := by
    unfold texActualR6LateZeroExitMaterial
    rw [ite_eq_right (early t ht)]
  obtain ⟨replay,quiet⟩ := texActualR6MountedMovingRangeSubBankMaterial W 2 (texActualR6LateStageCountMaterial W+3+32) (texActualR6LateZeroRoomMaterial W) C.zero
    (texActualR6LateZeroExitMaterial q W) (texActualR6LateRangeTwoDirectMaterial W C rest)
    lift S zero nonzero covered (texActualR6LateZeroExactRowMaterial W C rest) c paid internal
  refine ⟨replay,quiet,?_,?_⟩
  · rw [replay paid le_rfl]
    change out (run C.zero c paid).state=_
    rw [hit]
    unfold out texActualR6MovingRangeSubRetagMaterial texActualR6LateZeroExitMaterial
    rw [ite_eq_left rfl]
  · intro t cap
    rw [replay t cap]
    exact visits t cap

end TwoTapes.Physical.Preparation
