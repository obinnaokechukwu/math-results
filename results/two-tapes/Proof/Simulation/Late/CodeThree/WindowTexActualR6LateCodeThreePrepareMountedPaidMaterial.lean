module
public import WindowTexActualR6LateCodeThreeRangeOneRowsMaterial
public import WindowTexActualR6MountedMovingRangeSubBankMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact selected local code3 prepare bank measured rows in the same fixed
outer table. Producing terminal alone changes mode; raw tapes and
heads and all physical visits are preserved at every paid prefix. -/
theorem texActualR6LateCodeThreePrepareMountedPaidMaterial {q Q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration 15 a b) (paid:Nat)
    (early:∀ t<paid,(run C.prepared c t).state≠14)
    (hit:(run C.prepared c paid).state=14)
    (ownsA ownsB:Int→Prop)
    (visits:∀ t≤paid,ownsA (run C.prepared c t).headA ∧ ownsB (run C.prepared c t).headB) :
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 0
      (texActualR6LateCodeThreePrepareRoomMaterial W) (texActualR6LateCodeThreePrepareExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial out c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run C.prepared c t)) ∧
    (∀ t<paid,(run S seed t).state≠zero) ∧
    (run S seed paid).state=lift (texActualR6MovingRangeSubModeMaterial q W 1 15 (texActualR6LateCodeThreeChooseRoomMaterial W) (0:Fin 3)) ∧
    ∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB := by
  intro out seed
  have internal (t:Nat) (ht:t<paid) : texActualR6LateCodeThreePrepareExitMaterial q W (run C.prepared c t).state=none := by
    unfold texActualR6LateCodeThreePrepareExitMaterial
    exact ite_eq_right (early t ht)
  obtain ⟨replay,quiet⟩ := texActualR6MountedMovingRangeSubBankMaterial W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W) C.prepared
    (texActualR6LateCodeThreePrepareExitMaterial q W) (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest)
    lift S zero nonzero covered (texActualR6LateCodeThreePrepareExactRowMaterial W hk C rest) c paid internal
  refine ⟨replay,quiet,?_,?_⟩
  · rw [replay paid le_rfl]
    change out (run C.prepared c paid).state=_
    rw [hit]
    unfold out texActualR6MovingRangeSubRetagMaterial texActualR6LateCodeThreePrepareExitMaterial
    rw [ite_eq_left rfl]
  · intro t cap
    rw [replay t cap]
    exact visits t cap

end TwoTapes.Physical.Preparation
