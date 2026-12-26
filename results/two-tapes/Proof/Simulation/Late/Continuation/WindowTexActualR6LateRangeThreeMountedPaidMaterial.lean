module
public import WindowTexActualR6LateRangeThreeDirectMaterial
public import WindowTexActualR6MountedMovingRangeSubBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real paid selected range3 uses the actual nonfirst whole/short
repaint and retags only its attained final producing mode. Exact
mounted prefix preserves both physical tapes and heads. -/
theorem texActualR6LateRangeThreeMountedPaidMaterial {q Q p a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (loB hiB:Fin b→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (TexActualSuccessShiftA p a) b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 3),lift (texActualR6CoreModeMaterial q W 3 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 3)) x y,
      let cm:=texActualR6CoreModeMaterial q W 3 loc
      let z:=texActualR6RangeExtraIndexMaterial W 3 loc
      let row:=texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration (3+(W.slotFactor+11)+3) (TexActualSuccessShiftA p a) b) (paid:Nat)
    (early:∀ t<paid,(run (texOriginalActualMovingRepaintTable (K:=W.slotFactor) h0 hN hw ha hA hp loB hiB) c t).state≠
      texActualR6LateReturnRepaintDoneMaterial W)
    (hit:(run (texOriginalActualMovingRepaintTable (K:=W.slotFactor) h0 hN hw ha hA hp loB hiB) c paid).state=
      texActualR6LateReturnRepaintDoneMaterial W)
    (ownsA ownsB:Int→Prop)
    (visits:∀ t≤paid,ownsA (run (texOriginalActualMovingRepaintTable (K:=W.slotFactor) h0 hN hw ha hA hp loB hiB) c t).headA ∧
      ownsB (run (texOriginalActualMovingRepaintTable (K:=W.slotFactor) h0 hN hw ha hA hp loB hiB) c t).headB) :
    let L:=texOriginalActualMovingRepaintTable (K:=W.slotFactor) h0 hN hw ha hA hp loB hiB
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
      (texActualR6LateReturnRepaintExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial out c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run L c t)) ∧
    (∀ t<paid,(run S seed t).state≠zero) ∧
    (run S seed paid).state=lift (texActualR6LateReturnResetModeMaterial q W) ∧
    ∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB := by
  intro L out seed
  have internal (t:Nat) (ht:t<paid) : texActualR6LateReturnRepaintExitMaterial q W (run L c t).state=none := by
    unfold texActualR6LateReturnRepaintExitMaterial
    exact ite_eq_right (early t ht)
  obtain ⟨replay,quiet⟩ := texActualR6MountedMovingRangeSubBankMaterial W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
    L (texActualR6LateReturnRepaintExitMaterial q W)
    (texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest)
    lift S zero nonzero covered (texActualR6LateRangeThreeExactRowMaterial W h0 hN hw ha hA hp loB hiB rest) c paid internal
  refine ⟨replay,quiet,?_,?_⟩
  · rw [replay paid le_rfl]
    change out (run L c paid).state=_
    rw [hit]
    unfold out texActualR6MovingRangeSubRetagMaterial texActualR6LateReturnRepaintExitMaterial
    rw [ite_eq_left rfl]
  · intro t cap
    rw [replay t cap]
    exact visits t cap

end TwoTapes.Physical.Preparation
