module
public import WindowTexActualR6AllLanePhysicalRestMaterial
public import WindowTexActualR6FirstOrderPrefixMaterial
public import WindowTexActualSelectedAllLaneDistinctHighFactoryMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Finite mode-only exact selected bank endpoints. No expensive
specialized configuration or full outer width in the result. -/
theorem texActualR6CueOnlyAllLaneRetagModesMaterial {q Q n : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hWidth : 13≤W.epochAllLaneModes)
    (room : 0+n≤texActualR6CoreRangeWidthMaterial W 8) (np : 1<n)
    (stop : Fin n) (stopVal : stop.val=n-1)
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (i : Fin n) (iVal : i.val=0) :
    let retag:=fun j : Fin n=>lift (texActualR6MovingRangeSubRetagMaterial q W 8 0 room
      (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) j)
    retag i=lift (texActualR6FirstOrderEntryMaterial q W hWidth) ∧
    retag stop=lift (texActualR6MovingFirstReadyModeMaterial q W) :=by
  intro retag
  have notStop : i≠stop:=by
    intro eq
    have h:=congrArg Fin.val eq
    rw [iVal,stopVal] at h
    omega
  refine ⟨?_,?_⟩
  · change lift (texActualR6MovingRangeSubRetagMaterial q W 8 0 room
      (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) i)=_
    unfold texActualR6MovingRangeSubRetagMaterial
    simp only [ite_eq_right notStop]
    apply congrArg lift
    unfold texActualR6MovingRangeSubModeMaterial texActualR6FirstOrderEntryMaterial texActualR6FirstOrderModeMaterial
    apply congrArg (texActualR6CoreModeMaterial q W 8)
    apply Fin.ext
    change 0+i.val=0
    rw [Nat.zero_add,iVal]
  · change lift (texActualR6MovingRangeSubRetagMaterial q W 8 0 room
      (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) stop)=_
    unfold texActualR6MovingRangeSubRetagMaterial
    have terminal : (if stop=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none)=
        some (texActualR6MovingFirstReadyModeMaterial q W):=ite_eq_left rfl
    change lift (match (if stop=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) with
      | some target=>target
      | none=>texActualR6MovingRangeSubModeMaterial q W 8 0 room stop)=_
    rw [terminal]

/-- Actual local full bank seed is the reached cue's physical view,
with finite entry zero and exactly unchanged physical words/heads. -/
theorem texActualCueOnlyAllLaneLocalSeedFieldsMaterial {Q a b l : Nat}
    (entry : Fin l) (entryVal : entry.val=0) (c : Configuration Q a b) (repeats tail : Nat) :
    let localSeed:=phaseSpliceView entry c
    let prior:=texActualFixedLanePrefixSeedMaterial localSeed repeats
    let seed:=phaseSpliceOldCfg tail prior
    seed.state.val=0 ∧ seed.tapeA=c.tapeA ∧ seed.tapeB=c.tapeB ∧
      seed.headA=c.headA ∧ seed.headB=c.headB :=by
  intro localSeed prior seed
  have fields:=texActualMovingLaneSeedFieldsMaterial localSeed repeats
  have val : seed.state.val=prior.state.val:=rfl
  have zero : localSeed.state.val=0:=entryVal
  exact ⟨val.trans (fields.1.trans zero),fields.2.1,fields.2.2.1,fields.2.2.2.1,fields.2.2.2.2⟩

/-- Generic physical record equality, independent of the large selected
mode count. The actual retag changes only the finite mode. -/
theorem texActualRetagCfgOfFieldsMaterial {n Q a b : Nat}
    (retag : Fin n→Fin Q) (x : Configuration n a b) (y : Configuration Q a b)
    (state : retag x.state=y.state) (aEq : x.tapeA=y.tapeA) (bEq : x.tapeB=y.tapeB)
    (ha : x.headA=y.headA) (hb : x.headB=y.headB) :
    texActualMovingRetagCfgMaterial retag x=y:=by
  cases y
  cases x
  dsimp [texActualMovingRetagCfgMaterial] at *
  rw [state,aEq,bEq,ha,hb]

end TwoTapes.Physical.Preparation
