module
public import WindowTexActualR6MovingReturnSuffixRowsMaterial
public import WindowTexActualR6MountedMovingRangeSubBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual measured code2 return body and actual last/ordinary
decision are two contiguous subranges of one fixed chosen core.
The only mode edges are the literal authenticated original
producing terminals; all paid visits/raw writes and heads are
the identical local physical run. -/
theorem texActualR6MountedMovingReturnBodyMaterial {q Q a b K k : Nat} (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (body : Table (texOriginalActualMovingFullReturnCount K k) a b) (decision : Table 20 a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift : Fin (q+texActualR6CoreExtraMaterial W) → Fin Q) (S : Table Q a b) (zero : Fin Q)
    (nonzero : ∀ loc:Fin W.movingCopy,lift (texActualR6CoreModeMaterial q W 10 loc)≠zero)
    (covered : ∀ (loc:Fin W.movingCopy) x y,
      let cm:=texActualR6CoreModeMaterial q W 10 loc
      let z:=texActualR6RangeExtraIndexMaterial W 10 loc
      let row:=texActualR6MovingReturnSuffixMaterial W width fitWidth postWidth body decision rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c : Configuration (texOriginalActualMovingFullReturnCount K k) a b) (paid : Nat)
    (early : ∀ t<paid,(run body c t).state≠texOriginalActualMovingFullReturnPositiveStop K k ∧
      (run body c t).state≠texOriginalActualMovingFullReturnNegativeStop K k)
    (hit : (run body c paid).state=texOriginalActualMovingFullReturnPositiveStop K k ∨
      (run body c paid).state=texOriginalActualMovingFullReturnNegativeStop K k) :
    let room:=texActualR6MovingReturnBodyRoomMaterial W width
    let exit:=texActualR6MovingReturnExitMaterial q W width
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 10 0 room exit i)
    let seed:=texActualMovingRetagCfgMaterial out c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run body c t)) ∧
    (∀ t<paid,(run S seed t).state≠zero) ∧
    (run S seed paid).state=lift (texActualR6MovingReturnDecisionModeMaterial q W width 0) := by
  intro room exit out seed
  have no (t:Nat)(ht:t<paid) : exit (run body c t).state=none := by
    unfold exit texActualR6MovingReturnExitMaterial
    exact ite_eq_right (fun h=>h.elim (early t ht).1 (early t ht).2)
  obtain ⟨replay,nz⟩:=texActualR6MountedMovingRangeSubBankMaterial W 10 0 room body exit
    (texActualR6MovingReturnSuffixMaterial W width fitWidth postWidth body decision rest) lift S zero nonzero covered
    (texActualR6MovingReturnBodySuffixExactMaterial W width fitWidth postWidth body decision rest) c paid no
  refine ⟨replay,nz,?_⟩
  rw [replay paid le_rfl]
  change out (run body c paid).state=_
  unfold out texActualR6MovingRangeSubRetagMaterial exit texActualR6MovingReturnExitMaterial
  rw [ite_eq_left hit]

theorem texActualR6MountedMovingReturnDecisionMaterial {q Q a b K k : Nat} (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (body : Table (texOriginalActualMovingFullReturnCount K k) a b) (decision : Table 20 a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift : Fin (q+texActualR6CoreExtraMaterial W) → Fin Q) (S : Table Q a b) (zero : Fin Q)
    (nonzero : ∀ loc:Fin W.movingCopy,lift (texActualR6CoreModeMaterial q W 10 loc)≠zero)
    (covered : ∀ (loc:Fin W.movingCopy) x y,
      let cm:=texActualR6CoreModeMaterial q W 10 loc
      let z:=texActualR6RangeExtraIndexMaterial W 10 loc
      let row:=texActualR6MovingReturnSuffixMaterial W width fitWidth postWidth body decision rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c : Configuration 20 a b) (paid : Nat)
    (early : ∀ t<paid,(run decision c t).state≠texOriginalActualMovingOrdinaryStop ∧
      (run decision c t).state≠texOriginalActualMovingLastStop)
    (hit : (run decision c paid).state=texOriginalActualMovingOrdinaryStop ∨
      (run decision c paid).state=texOriginalActualMovingLastStop) :
    let count:=texOriginalActualMovingFullReturnCount K k
    let room:=texActualR6MovingReturnDecisionRoomMaterial W width
    let exit:=texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 10 count room exit i)
    let seed:=texActualMovingRetagCfgMaterial out c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run decision c t)) ∧
    (∀ t<paid,(run S seed t).state≠zero) ∧
    ((run S seed paid).state=lift (texActualR6MovingFitModeMaterial q W fitWidth ⟨0,by unfold texActualDetectorAllFitCount; omega⟩) ∨
      (run S seed paid).state=lift (texActualR6MovingLastEntryMaterial q W postWidth)) := by
  intro count room exit out seed
  have no (t:Nat)(ht:t<paid) : exit (run decision c t).state=none := by
    unfold exit texActualR6MovingReturnDecisionExitMaterial
    rw [ite_eq_right (early t ht).1,ite_eq_right (early t ht).2]
  obtain ⟨replay,nz⟩:=texActualR6MountedMovingRangeSubBankMaterial W 10 count room decision exit
    (texActualR6MovingReturnSuffixMaterial W width fitWidth postWidth body decision rest) lift S zero nonzero covered
    (texActualR6MovingReturnDecisionSuffixExactMaterial W width fitWidth postWidth body decision rest) c paid no
  refine ⟨replay,nz,?_⟩
  rw [replay paid le_rfl]
  change out (run decision c paid).state=_ ∨ out (run decision c paid).state=_
  unfold out texActualR6MovingRangeSubRetagMaterial
  rcases hit with ordinary|last
  · left
    rw [ordinary]
    change lift (match exit texOriginalActualMovingOrdinaryStop with
      | some target=>target
      | none=>texActualR6MovingRangeSubModeMaterial q W 10 count room texOriginalActualMovingOrdinaryStop)=_
    unfold exit texActualR6MovingReturnDecisionExitMaterial
    rw [ite_eq_left rfl]
  · right
    rw [last]
    change lift (match exit texOriginalActualMovingLastStop with
      | some target=>target
      | none=>texActualR6MovingRangeSubModeMaterial q W 10 count room texOriginalActualMovingLastStop)=_
    unfold exit texActualR6MovingReturnDecisionExitMaterial
    rw [ite_eq_right (by decide : texOriginalActualMovingLastStop≠texOriginalActualMovingOrdinaryStop),ite_eq_left rfl]

end TwoTapes.Physical.Preparation
