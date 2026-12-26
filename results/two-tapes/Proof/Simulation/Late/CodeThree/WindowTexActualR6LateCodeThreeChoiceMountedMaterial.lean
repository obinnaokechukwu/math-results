module
public import WindowTexActualR6LateCodeThreeRangeOneRowsMaterial
public import WindowTexActualR6MountedMovingRangeSubBankMaterial
public import WindowTexOriginalLateDirectActualZeroChoiceAtShortHigh
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exactly one actual selected zero/positive choice reads the
measured short-low bit at the true physical B short high. Its
producing tick launches the appropriate local readback bank. -/
theorem texActualR6LateCodeThreeChoiceMountedMaterial {q Q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b) (low:Fin b→Bool)
    (choiceRows:C.choose=texOriginalLateDirectZeroChoice low)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration 3 a b) (B0 Bc:Int) (m e:Nat) (scale:m=2^e) (pos:0<m)
    (entry:c.state=0) (atHigh:c.headB=Bc-2) (align:B0+Int.ofNat (m-1)=Bc-2)
    (chart:∀ i<m,low (c.tapeB (B0+Int.ofNat i))=decide (i=0))
    (ownsA ownsB:Int→Prop) (aLease:ownsA c.headA) (bLease:ownsB (Bc-2)) :
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 15
      (texActualR6LateCodeThreeChooseRoomMaterial W) (texActualR6LateCodeThreeChooseExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial out c
    let y:=run S seed 1
    y.state=(if e=0 then lift (texActualR6MovingRangeSubModeMaterial q W 1 35
       (texActualR6LateCodeThreeZeroRoomMaterial W) (0:Fin 15))
      else lift (texActualR6MovingRangeSubModeMaterial q W 1 18
       (texActualR6LateCodeThreePositiveRoomMaterial W) (0:Fin 17))) ∧
    y.tapeA=c.tapeA ∧ y.tapeB=c.tapeB ∧ y.headA=c.headA ∧ y.headB=c.headB ∧
    (∀ t<1,(run S seed t).state≠zero) ∧
    ∀ t≤1,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB := by
  intro out seed y
  obtain ⟨hit,visits⟩:=texOriginalLateDirectActualZeroChoiceAtShortHigh low c B0 Bc m e
    scale pos entry atHigh align chart ownsA ownsB aLease bLease
  rw [←choiceRows] at hit visits
  have internal (t:Nat) (ht:t<1) : texActualR6LateCodeThreeChooseExitMaterial q W (run C.choose c t).state=none := by
    have eq:t=0:=by omega
    subst t
    change texActualR6LateCodeThreeChooseExitMaterial q W c.state=none
    rw [entry]
    unfold texActualR6LateCodeThreeChooseExitMaterial
    rw [ite_eq_right (by decide:(0:Fin 3)≠1),ite_eq_right (by decide:(0:Fin 3)≠2)]
  obtain ⟨replay,quiet⟩:=texActualR6MountedMovingRangeSubBankMaterial W 1 15
    (texActualR6LateCodeThreeChooseRoomMaterial W) C.choose (texActualR6LateCodeThreeChooseExitMaterial q W)
    (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest) lift S zero nonzero covered
    (texActualR6LateCodeThreeChooseExactRowMaterial W hk C rest) c 1 internal
  have exactEnd:y=texActualMovingRetagCfgMaterial out (run C.choose c 1) := replay 1 le_rfl
  refine ⟨?_,?_,?_,?_,?_,quiet,?_⟩
  · rw [exactEnd,hit]
    change out (if e=0 then 1 else 2)=_
    by_cases zeroE:e=0
    · rw [ite_eq_left zeroE,ite_eq_left zeroE]
      unfold out texActualR6MovingRangeSubRetagMaterial texActualR6LateCodeThreeChooseExitMaterial
      rw [ite_eq_left rfl]
    · rw [ite_eq_right zeroE,ite_eq_right zeroE]
      unfold out texActualR6MovingRangeSubRetagMaterial texActualR6LateCodeThreeChooseExitMaterial
      rw [ite_eq_right (by decide:(2:Fin 3)≠1),ite_eq_left rfl]
  · rw [exactEnd,hit] ; rfl
  · rw [exactEnd,hit] ; rfl
  · rw [exactEnd,hit] ; rfl
  · rw [exactEnd,hit] ; rfl
  · intro t cap
    rw [replay t cap]
    exact visits t cap

end TwoTapes.Physical.Preparation
