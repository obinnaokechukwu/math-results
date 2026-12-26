module
public import WindowTexOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow
public import WindowTexCounterActualArbitrarySlotDecision
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Physical post-direct decision: first the just-returned Aj/D
pose seeks the original arithmetic low along real protected guides.
Then the actual original 2u ripple measures the next index or real
last overflow on the same newly mounted finite continuation. -/
theorem texActualLaterDirectStationaryDecisionFullMaterial {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool) (c : Configuration 2 a b)
    (entry : c.state=0) (Aj D Bc arithmeticLow : Int)
    (atA : c.headA=Aj) (atB : c.headB=D) (span : D≤Bc-1)
    (u j : Nat) (pos : 0<u) (high : arithmeticLow+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w := c.tapeB (arithmeticLow+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex : texSlotCounterValue u (fun i=>F.digit (c.tapeB (arithmeticLow+Int.ofNat i)))=j)
    (ownsA ownsB counterWrite : Int → Prop) (ownA : ownsA Aj)
    (corridor : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (arithmeticLow+Int.ofNat i) ∧ counterWrite (arithmeticLow+Int.ofNat i)) :
    let near := texOriginalRetainedSeekParentRight (a:=a) guide
    let goLow := phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=b))
      (texOriginalWritebackParkedBLeftTable F.lo) (1 : Fin 2) (0 : Fin 2)
    let seek := phaseSpliceTable near goLow (1 : Fin 2) (phaseSpliceOldMode 2 (0 : Fin 2))
    let reached := phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1 : Fin 2))
    let T := phaseSpliceTable seek (texSlotCounterAdvanceTable F) reached (0 : Fin 6)
    let beginSlot := phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c)
    let R := run T beginSlot
    let seekPaid := ((Bc-1)-D).toNat+1 + (1+((Bc-1)-1-arithmeticLow).toNat+1)
    let y := R (seekPaid+2*u)
    j<2^u ∧ y.headA=Aj ∧ y.headB=arithmeticLow ∧ y.tapeA=c.tapeA ∧
    (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠arithmeticLow+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (∀ i<u,let w:=y.tapeB (arithmeticLow+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    (∀ t≤seekPaid+2*u,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<seekPaid+2*u,(R t).state≠phaseSpliceNewMode 6 (4:Fin 6) ∧
      (R t).state≠phaseSpliceNewMode 6 (5:Fin 6)) ∧
    (j+1<2^u → y.state=phaseSpliceNewMode 6 (4 : Fin 6) ∧
      texSlotCounterValue u (fun i=>F.digit (y.tapeB (arithmeticLow+Int.ofNat i)))=j+1) ∧
    (j+1=2^u → y.state=phaseSpliceNewMode 6 (5 : Fin 6) ∧
      texSlotCounterValue u (fun i=>F.digit (y.tapeB (arithmeticLow+Int.ofNat i)))=0) := by
  intro near goLow seek reached T beginSlot R seekPaid y
  let seed := phaseSpliceOldCfg 4 c
  let lowView : Configuration 6 a b := ⟨0,c.tapeA,c.tapeB,Aj,arithmeticLow⟩
  have route : ReadOnlyBankRun seek seed seekPaid reached Aj arithmeticLow ownsA ownsB :=
    texOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow F guide c entry Aj D Bc
      arithmeticLow atA atB span u pos high rightChart ruler ownsA ownsB ownA corridor
      (fun i h=>(arith i h).1)
  have hit : (run seek seed seekPaid).state=reached := congrArg Configuration.state route.2.1
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst seek (texSlotCounterAdvanceTable F) reached (0 : Fin 6)
    seed seekPaid hit route.1
  have spliceStart : phaseSpliceView (0 : Fin 6) (run seek seed seekPaid)=lowView := by
    rw [route.2.1]
    rfl
  have time : 2*u-1+1=2*u := by omega
  have mount := post (2*u-1)
  rw [time,spliceStart] at mount
  have cast : y=phaseSpliceNewCfg 6 (run (texSlotCounterAdvanceTable F) lowView (2*u)) := mount
  obtain ⟨bound,head,_,more,last⟩ := texSlotCounterActualSlotDecision F lowView u j pos rfl actualIndex
    ownsA ownsB counterWrite ownA arith ruler
  obtain ⟨_,_,earlyCounter,_,_,visits,_,keepB,outside,marks,_⟩ :=
    texSlotCounterAdvanceMeasured F lowView u pos rfl ownsA ownsB counterWrite ownA arith ruler
  have aHeld : (run (texSlotCounterAdvanceTable F) lowView (2*u)).tapeA=c.tapeA :=
    (visits (2*u) (Nat.le_refl _)).2.1
  have aStill : (run (texSlotCounterAdvanceTable F) lowView (2*u)).headA=Aj :=
    (visits (2*u) (Nat.le_refl _)).1
  rw [cast]
  refine ⟨bound,aStill,head,aHeld,?_,?_,?_,?_,?_,?_,?_⟩
  · exact keepB (2*u) (Nat.le_refl _)
  · exact outside (2*u) (Nat.le_refl _)
  · intro i hi
    exact (marks i hi).2
  · intro t ht
    by_cases first:t≤seekPaid
    · have replay : R t=phaseSpliceOldCfg 6 (run seek seed t) := pre t first
      rw [replay]
      exact route.2.2 t first
    · let i:=t-seekPaid-1
      have eq:seekPaid+(i+1)=t:=by dsimp [i]; omega
      have cap:i+1≤2*u:=by dsimp [i]; omega
      have replay:=post i
      rw [spliceStart,eq] at replay
      have reachedAt : R t=phaseSpliceNewCfg 6 (run (texSlotCounterAdvanceTable F) lowView (i+1)) := replay
      rw [reachedAt]
      exact ⟨(visits _ cap).2.2.1,(visits _ cap).2.2.2⟩
  · intro t ht
    by_cases first:t≤seekPaid
    · have replay : R t=phaseSpliceOldCfg 6 (run seek seed t) := pre t first
      rw [replay]
      constructor
      · intro eq
        have e:=congrArg Fin.val eq
        change (run seek seed t).state.val=6+4 at e
        have lim:=(run seek seed t).state.isLt
        omega
      · intro eq
        have e:=congrArg Fin.val eq
        change (run seek seed t).state.val=6+5 at e
        have lim:=(run seek seed t).state.isLt
        omega
    · let i:=t-seekPaid-1
      have eq:seekPaid+(i+1)=t:=by dsimp [i]; omega
      have cap:i+1<2*u:=by dsimp [i]; omega
      have replay:=post i
      rw [spliceStart,eq] at replay
      have reachedAt : R t=phaseSpliceNewCfg 6 (run (texSlotCounterAdvanceTable F) lowView (i+1)) := replay
      rw [reachedAt]
      obtain ⟨notMore,notLast⟩:=earlyCounter (i+1) cap
      constructor
      · intro eq
        apply notMore
        apply Fin.ext
        have e:=congrArg Fin.val eq
        change 6+(run (texSlotCounterAdvanceTable F) lowView (i+1)).state.val=6+4 at e
        omega
      · intro eq
        apply notLast
        apply Fin.ext
        have e:=congrArg Fin.val eq
        change 6+(run (texSlotCounterAdvanceTable F) lowView (i+1)).state.val=6+5 at e
        omega
  · intro less
    obtain ⟨branch,value⟩ := more less
    exact ⟨congrArg (phaseSpliceNewMode 6) branch,value⟩
  · intro stop
    obtain ⟨branch,value⟩ := last stop
    exact ⟨congrArg (phaseSpliceNewMode 6) branch,value⟩

end TwoTapes.Physical.Preparation
