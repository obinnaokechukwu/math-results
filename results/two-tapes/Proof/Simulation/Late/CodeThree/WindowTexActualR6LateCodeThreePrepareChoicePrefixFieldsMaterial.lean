module
public import WindowTexActualR6LateCodeThreePrepareMountedPaidMaterial
public import WindowTexActualR6LateCodeThreeChoiceMountedMaterial
public import WindowTexActualLateProjectedRowRunCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The physical prepare15 actually reaches the short-high at Bc−2.
The subsequent single paid observation uses its unchanged actual B;
the same fixed S starts the observed readback branch, preserving
all actual fields and paid-head visits. -/
theorem texActualR6LateCodeThreePrepareChoicePrefixFieldsMaterial {q Q a b:Nat} {α β : Type} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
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
    (Aobs : Fin a→α) (Bobs : Fin b→β)
    (prepHeld : ∀ q x y,Aobs (C.prepared q x y).writeA=Aobs x ∧ Bobs (C.prepared q x y).writeB=Bobs y)
    (c:Configuration 15 a b) (paid:Nat)
    (early:∀ t<paid,(run C.prepared c t).state≠14)
    (hit:(run C.prepared c paid).state=14)
    (B0 Bc:Int) (m e:Nat) (scale:m=2^e) (pos:0<m)
    (atHigh:(run C.prepared c paid).headB=Bc-2) (sameB:(run C.prepared c paid).tapeB=c.tapeB)
    (align:B0+Int.ofNat (m-1)=Bc-2)
    (chart:∀ i<m,low (c.tapeB (B0+Int.ofNat i))=decide (i=0))
    (ownsA ownsB:Int→Prop)
    (visits:∀ t≤paid,ownsA (run C.prepared c t).headA ∧ ownsB (run C.prepared c t).headB) :
    let prepOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 0
      (texActualR6LateCodeThreePrepareRoomMaterial W) (texActualR6LateCodeThreePrepareExitMaterial q W) i)
    let _choiceOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 15
      (texActualR6LateCodeThreeChooseRoomMaterial W) (texActualR6LateCodeThreeChooseExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial prepOut c
    let p:=run C.prepared c paid
    let _x:=phaseSpliceView (0:Fin 3) p
    let y:=run S seed (paid+1)
    y.state=(if e=0 then lift (texActualR6MovingRangeSubModeMaterial q W 1 35
       (texActualR6LateCodeThreeZeroRoomMaterial W) (0:Fin 15))
      else lift (texActualR6MovingRangeSubModeMaterial q W 1 18
       (texActualR6LateCodeThreePositiveRoomMaterial W) (0:Fin 17))) ∧
    y.tapeA=p.tapeA ∧ y.tapeB=p.tapeB ∧ y.headA=p.headA ∧ y.headB=p.headB ∧
    (∀ t<paid+1,(run S seed t).state≠zero) ∧
    (∀ t≤paid+1,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    (∀ t≤paid+1,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (∀ z,Bobs ((run S seed t).tapeB z)=Bobs (seed.tapeB z))) := by
  intro prepOut choiceOut seed p x y
  obtain ⟨replay,quiet,_,owned⟩:=texActualR6LateCodeThreePrepareMountedPaidMaterial W hk C rest lift S zero
    nonzero covered c paid early hit ownsA ownsB visits
  have rawChart (i:Nat) (hi:i<m) : low (x.tapeB (B0+Int.ofNat i))=decide (i=0) := by
    change low (p.tapeB (B0+Int.ofNat i))=_
    rw [show p.tapeB=c.tapeB from sameB]
    exact chart i hi
  have ownB:ownsB (Bc-2) := atHigh ▸ (visits paid le_rfl).2
  obtain ⟨branch,ta,tb,ha,hb,choiceQuiet,choiceVisits⟩:=
    texActualR6LateCodeThreeChoiceMountedMaterial W hk C low choiceRows rest lift S zero nonzero covered
      x B0 Bc m e scale pos rfl atHigh align rawChart ownsA ownsB (visits paid le_rfl).1 ownB
  let choiceSeed:=texActualMovingRetagCfgMaterial choiceOut x
  have modeEq:prepOut p.state=choiceOut 0 := by
    change prepOut (run C.prepared c paid).state=choiceOut 0
    rw [hit]
    unfold prepOut choiceOut texActualR6MovingRangeSubRetagMaterial
      texActualR6LateCodeThreePrepareExitMaterial texActualR6LateCodeThreeChooseExitMaterial
    rw [ite_eq_left rfl,ite_eq_right (by decide:(0:Fin 3)≠1),ite_eq_right (by decide:(0:Fin 3)≠2)]
  have seam:run S seed paid=choiceSeed := by
    have h:=replay paid le_rfl
    change run S seed paid=texActualMovingRetagCfgMaterial prepOut p at h
    rw [h]
    unfold choiceSeed texActualMovingRetagCfgMaterial
    change (⟨prepOut p.state,p.tapeA,p.tapeB,p.headA,p.headB⟩:Configuration Q a b)=
      ⟨choiceOut 0,p.tapeA,p.tapeB,p.headA,p.headB⟩
    rw [modeEq]
  have finish:y=run S choiceSeed 1 := by
    change step S (run S seed paid)=step S choiceSeed
    rw [seam]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [finish]
    exact branch
  · rw [finish]
    exact ta
  · rw [finish]
    exact tb
  · rw [finish]
    exact ha
  · rw [finish]
    exact hb
  · intro t cap
    by_cases first:t<paid
    · exact quiet t first
    · have eq:t=paid := by omega
      subst t
      rw [seam]
      exact choiceQuiet 0 (by decide)
  · intro t cap
    by_cases first:t≤paid
    · exact owned t first
    · have eq:t=paid+1 := by omega
      subst t
      rw [show run S seed (paid+1)=run S choiceSeed 1 from finish]
      exact choiceVisits 1 le_rfl

  · intro t cap
    have initialHeld:=texActualLateProjectedMountedRunCustodyMaterial C.prepared S prepOut Aobs Bobs prepHeld c seed paid rfl replay
    by_cases before : t≤paid
    · exact initialHeld t before
    · have eq : t=paid+1 := by omega
      subst t
      rw [show run S seed (paid+1)=run S choiceSeed 1 from finish,ta,tb]
      have localHeld:=texActualLateProjectedRowRunCustodyMaterial C.prepared Aobs Bobs prepHeld c paid
      exact localHeld

end TwoTapes.Physical.Preparation
