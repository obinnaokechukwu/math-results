module
public import WindowTexActualR6MountedMovingReturnDecisionMaterial
public import WindowTexActualR6MovingPostPieceChainMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual body/decision producing seam on the same fixed S.
The decision seed is exactly the reached body's physical output
with the literal decision start mode; no extra row or independent
future configuration. Every actual paid prefix remains quiet. -/
theorem texActualR6MovingReturnChainMaterialAndReplay {q Q a b K k : Nat} (W : TexActualR6CoreWidthsMaterial)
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
    (c : Configuration (texOriginalActualMovingFullReturnCount K k) a b) (bodyPaid decisionPaid : Nat)
    (bodyEarly : ∀ t<bodyPaid,(run body c t).state≠texOriginalActualMovingFullReturnPositiveStop K k ∧
      (run body c t).state≠texOriginalActualMovingFullReturnNegativeStop K k)
    (bodyHit : (run body c bodyPaid).state=texOriginalActualMovingFullReturnPositiveStop K k ∨
      (run body c bodyPaid).state=texOriginalActualMovingFullReturnNegativeStop K k)
    (ownsA ownsB : Int → Prop)
    (bodyVisits : ∀ t≤bodyPaid,ownsA (run body c t).headA ∧ ownsB (run body c t).headB)
    (decisionEarly : let x:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 (phaseSpliceView (0:Fin 2) (run body c bodyPaid)))
      ∀ t<decisionPaid,(run decision x t).state≠texOriginalActualMovingOrdinaryStop ∧
        (run decision x t).state≠texOriginalActualMovingLastStop)
    (decisionHit : let x:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 (phaseSpliceView (0:Fin 2) (run body c bodyPaid)))
      (run decision x decisionPaid).state=texOriginalActualMovingOrdinaryStop ∨
      (run decision x decisionPaid).state=texOriginalActualMovingLastStop)
    (decisionVisits : let x:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 (phaseSpliceView (0:Fin 2) (run body c bodyPaid)))
      ∀ t≤decisionPaid,ownsA (run decision x t).headA ∧ ownsB (run decision x t).headB) :
    let bodyRoom:=texActualR6MovingReturnBodyRoomMaterial W width
    let bodyExit:=texActualR6MovingReturnExitMaterial q W width
    let bodyOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 10 0 bodyRoom bodyExit i)
    let seed:=texActualMovingRetagCfgMaterial bodyOut c
    let count:=texOriginalActualMovingFullReturnCount K k
    let decisionRoom:=texActualR6MovingReturnDecisionRoomMaterial W width
    let decisionExit:=texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth
    let decisionOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 10 count decisionRoom decisionExit i)
    let decisionLocal:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 (phaseSpliceView (0:Fin 2) (run body c bodyPaid)))
    let finish:=texActualMovingRetagCfgMaterial decisionOut (run decision decisionLocal decisionPaid)
    let paid:=bodyPaid+decisionPaid
    run S seed paid=finish ∧
    (∀ t<paid,(run S seed t).state≠zero) ∧
    (∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    (finish.state=lift (texActualR6MovingFitModeMaterial q W fitWidth ⟨0,by unfold texActualDetectorAllFitCount; omega⟩) ∨
      finish.state=lift (texActualR6MovingLastEntryMaterial q W postWidth)) ∧
    (∀ t≤bodyPaid,run S seed t=texActualMovingRetagCfgMaterial bodyOut (run body c t)) ∧
    (∀ t≤decisionPaid,run S seed (bodyPaid+t)=texActualMovingRetagCfgMaterial decisionOut (run decision decisionLocal t)) := by
  intro bodyRoom bodyExit bodyOut seed count decisionRoom decisionExit decisionOut decisionLocal finish paid
  obtain ⟨bodyReplay,bodyQuiet,bodyMode⟩ :=
    texActualR6MountedMovingReturnBodyMaterial W width fitWidth postWidth body decision rest lift S zero nonzero covered c bodyPaid bodyEarly bodyHit
  let nextSeed:=texActualMovingRetagCfgMaterial decisionOut decisionLocal
  have nextMode : nextSeed.state=lift (texActualR6MovingReturnDecisionModeMaterial q W width 0) := by
    change decisionOut 0=_
    have no : decisionExit 0=none := by
      unfold decisionExit texActualR6MovingReturnDecisionExitMaterial
      have ordinary : (0:Fin 20)≠texOriginalActualMovingOrdinaryStop:=by decide
      have last : (0:Fin 20)≠texOriginalActualMovingLastStop:=by decide
      rw [ite_eq_right ordinary,ite_eq_right last]
    unfold decisionOut texActualR6MovingRangeSubRetagMaterial
    rw [no]
    rfl
  have seam : run S seed bodyPaid=nextSeed := by
    have h : run S seed bodyPaid=texActualMovingRetagCfgMaterial bodyOut (run body c bodyPaid) := bodyReplay bodyPaid le_rfl
    have st : (run S seed bodyPaid).state=nextSeed.state := bodyMode.trans nextMode.symm
    have ea0 : (run S seed bodyPaid).tapeA=(texActualMovingRetagCfgMaterial bodyOut (run body c bodyPaid)).tapeA := congrArg Configuration.tapeA h
    have eb0 : (run S seed bodyPaid).tapeB=(texActualMovingRetagCfgMaterial bodyOut (run body c bodyPaid)).tapeB := congrArg Configuration.tapeB h
    have ha0 : (run S seed bodyPaid).headA=(texActualMovingRetagCfgMaterial bodyOut (run body c bodyPaid)).headA := congrArg Configuration.headA h
    have hb0 : (run S seed bodyPaid).headB=(texActualMovingRetagCfgMaterial bodyOut (run body c bodyPaid)).headB := congrArg Configuration.headB h
    have ea : (run S seed bodyPaid).tapeA=nextSeed.tapeA := ea0
    have eb : (run S seed bodyPaid).tapeB=nextSeed.tapeB := eb0
    have ha : (run S seed bodyPaid).headA=nextSeed.headA := ha0
    have hb : (run S seed bodyPaid).headB=nextSeed.headB := hb0
    have eta (x:Configuration Q a b) : x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by cases x; rfl
    rw [eta (run S seed bodyPaid),eta nextSeed,st,ea,eb,ha,hb]
  obtain ⟨decisionReplay,decisionQuiet,decisionMode⟩ :=
    texActualR6MountedMovingReturnDecisionMaterial W width fitWidth postWidth body decision rest lift S zero nonzero covered
      decisionLocal decisionPaid decisionEarly decisionHit
  have final : run S seed paid=finish := by
    change run S seed (bodyPaid+decisionPaid)=_
    rw [texActualMovingRunAddMaterial,seam]
    exact decisionReplay decisionPaid le_rfl
  refine ⟨final,?_,?_,?_,bodyReplay,?_⟩
  · intro t ht
    by_cases before:t<bodyPaid
    · exact bodyQuiet t before
    · have add:bodyPaid+(t-bodyPaid)=t:=by omega
      have later:t-bodyPaid<decisionPaid:=by dsimp [paid] at ht; omega
      rw [←add,texActualMovingRunAddMaterial,seam]
      exact decisionQuiet _ later
  · intro t ht
    by_cases before:t≤bodyPaid
    · rw [bodyReplay t before]
      exact bodyVisits t before
    · have add:bodyPaid+(t-bodyPaid)=t:=by omega
      have later:t-bodyPaid≤decisionPaid:=by dsimp [paid] at ht; omega
      have replayAt : run S nextSeed (t-bodyPaid)=texActualMovingRetagCfgMaterial decisionOut (run decision decisionLocal (t-bodyPaid)) := decisionReplay _ later
      rw [←add,texActualMovingRunAddMaterial,seam,replayAt]
      exact decisionVisits _ later
  · have h:=decisionReplay decisionPaid le_rfl
    change run S nextSeed decisionPaid=finish at h
    rw [←h]
    exact decisionMode
  · intro t ht
    rw [texActualMovingRunAddMaterial,seam]
    exact decisionReplay t ht

end TwoTapes.Physical.Preparation
