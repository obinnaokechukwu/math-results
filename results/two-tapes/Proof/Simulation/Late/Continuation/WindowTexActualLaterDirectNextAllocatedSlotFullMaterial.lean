module
public import WindowTexActualLaterDirectStationaryDecisionFullMaterial
public import WindowTexOriginalResumeMountNextSlotOnlyOnMore
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The first more result of the measured direct-return counter is
the actual gate into the allocated next slot. No motion is added to
the last result. The A guide is read on the reached words, proved
unchanged by the entire D-to-counter stage. -/
theorem texActualLaterDirectNextAllocatedSlotFullMaterial {q a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool) (c : Configuration 2 a b)
    (entry : c.state=0) (D Bc arithmeticLow : Int)
    (atB : c.headB=D) (span : D≤Bc-1)
    (u j K m : Nat) (pos : 0<u) (width : 0<K*m)
    (high : arithmeticLow+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w := c.tapeB (arithmeticLow+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex : texSlotCounterValue u (fun i=>F.digit (c.tapeB (arithmeticLow+Int.ofNat i)))=j)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (allocatedSeed : Configuration 6 a b) (allocated : Configuration q a b)
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (low : Fin a → Bool)
    (readFirst : ∀ y l h,low (putFirst y l h)=l)
    (readLater : ∀ y l h,low (putLater y l h)=l)
    (atA : c.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)))
    (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB counterWrite : Int → Prop) (ownA : ownsA c.headA)
    (corridor : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (arithmeticLow+Int.ofNat i) ∧ counterWrite (arithmeticLow+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t))) :
    let near := texOriginalRetainedSeekParentRight (a:=a) guide
    let goLow := phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=b))
      (texOriginalWritebackParkedBLeftTable F.lo) (1 : Fin 2) (0 : Fin 2)
    let seek := phaseSpliceTable near goLow (1 : Fin 2) (phaseSpliceOldMode 2 (0 : Fin 2))
    let reached := phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1 : Fin 2))
    let counter := phaseSpliceTable seek (texSlotCounterAdvanceTable F) reached (0 : Fin 6)
    let seed := phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c)
    let clock := ((Bc-1)-D).toNat+1 + (1+((Bc-1)-1-arithmeticLow).toNat+1) + 2*u
    let more := phaseSpliceNewMode 6 (4 : Fin 6)
    let last := phaseSpliceNewMode 6 (5 : Fin 6)
    let y := run counter seed clock
    let nextA := allocatedSeed.headA+Int.ofNat ((j+1)*(K*m))
    let T := phaseSpliceTable counter (texOriginalResumeNextSlotLowTable low) more (0 : Fin 3)
    let R := run T (phaseSpliceOldCfg 3 seed)
    (∀ t≤clock,R t=phaseSpliceOldCfg 3 (run counter seed t)) ∧
    (∀ t≤clock,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<clock,(R t).state≠phaseSpliceOldMode 3 last) ∧
    y.headA=c.headA ∧ y.headB=arithmeticLow ∧ y.tapeA=c.tapeA ∧
    (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠arithmeticLow+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (j+1<2^u →
      R (clock+(1+K*m))=⟨phaseSpliceNewMode 12 (2 : Fin 3),y.tapeA,y.tapeB,nextA,arithmeticLow⟩ ∧
      texSlotCounterValue u (fun i=>F.digit (y.tapeB (arithmeticLow+Int.ofNat i)))=j+1 ∧
      (∀ t≤clock+(1+K*m),ownsA (R t).headA ∧ ownsB (R t).headB) ∧
      (∀ t<clock+(1+K*m),(R t).state≠phaseSpliceNewMode 12 (2:Fin 3))) ∧
    (j+1=2^u → (R clock).state=phaseSpliceOldMode 3 last ∧ (R clock).headB=arithmeticLow ∧
      texSlotCounterValue u (fun i=>F.digit (y.tapeB (arithmeticLow+Int.ofNat i)))=0) := by
  intro near goLow seek reached counter seed clock more last y nextA T R
  obtain ⟨bound,hA,hB,holdA,heldRaw,heldOutside,_,ownPrefix,before,onMore,onLast⟩ :=
    texActualLaterDirectStationaryDecisionFullMaterial F guide c entry c.headA D Bc arithmeticLow
      rfl atB span u j pos high rightChart ruler actualIndex ownsA ownsB counterWrite ownA corridor arith
  have distinct : more≠last := by decide
  have atNext (state : y.state=more) :
      ReadOnlyBankRun (texOriginalResumeNextSlotLowTable low)
        (phaseSpliceView (0 : Fin 3) y) (1+K*m) 2 nextA arithmeticLow ownsA ownsB := by
    have le : j+1≤2^u := Nat.succ_le_of_lt bound
    have notLast : j+1≠2^u := fun h => distinct (state.symm.trans (onLast h).1)
    have small : j+1<2^u := lt_of_le_of_ne le notLast
    let atLow := phaseSpliceView (0 : Fin 3) y
    have pose : atLow.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)) := hA.trans atA
    have same (z : Int) : low (atLow.tapeA z)=low (allocated.tapeA z) := by
      change low (y.tapeA z)=_
      rw [holdA]
      exact guideHeld z
    have park : ownsB atLow.headB := (ownPrefix clock (Nat.le_refl _)).2
    have paid := texOriginalResumeNextSlotLowFromActualPaintedFrame K m (2^u) j width small
      putFirst putLater allocatedSeed allocated guides low readFirst readLater atLow rfl pose same
      ownsA ownsB wholeLease park
    have head : atLow.headB=arithmeticLow := hB
    rw [head] at paid
    exact paid
  obtain ⟨prefRun,final,advance⟩ :=
    texOriginalResumeMountNextSlotOnlyOnMore counter seed clock (K*m) more last (fun t ht=>(before t ht).1) low
      nextA arithmeticLow ownsA ownsB ownPrefix hB atNext
  change (∀ t≤clock,R t=phaseSpliceOldCfg 3 (run counter seed t)) at prefRun
  refine ⟨prefRun,?_,?_,hA,hB,holdA,heldRaw,heldOutside,?_,?_⟩
  · intro t ht
    rw [prefRun t ht]
    exact ownPrefix t ht
  · intro t ht eq
    rw [prefRun t ht.le] at eq
    apply (before t ht).2
    apply Fin.ext
    have val:=congrArg (fun i:Fin 15=>i.val) eq
    exact val
  · intro small
    obtain ⟨mode,index⟩ := onMore small
    obtain ⟨out,visited⟩ := advance mode
    refine ⟨out,index,visited,?_⟩
    have nxt:=atNext mode
    obtain ⟨_,after⟩:=runPhaseSpliceAtFirst counter (texOriginalResumeNextSlotLowTable low)
      more (0:Fin 3) seed clock mode (fun t ht=>(before t ht).1)
    intro t ht
    by_cases oldTime:t≤clock
    · rw [prefRun t oldTime]
      intro eq
      have e:=congrArg Fin.val eq
      change (run counter seed t).state.val=12+2 at e
      have lim:=(run counter seed t).state.isLt
      omega
    · let i:=t-clock-1
      have time:clock+(i+1)=t:=by dsimp [i]; omega
      have cap:i+1<1+K*m:=by dsimp [i]; omega
      have replay:=after i
      rw [time] at replay
      have actual:R t=phaseSpliceNewCfg 12 (run (texOriginalResumeNextSlotLowTable low) (phaseSpliceView (0:Fin 3) y) (i+1)) := replay
      rw [actual]
      intro eq
      apply nxt.1 (i+1) cap
      apply Fin.ext
      have e:=congrArg Fin.val eq
      change 12+(run (texOriginalResumeNextSlotLowTable low) (phaseSpliceView (0:Fin 3) y) (i+1)).state.val=12+2 at e
      omega
  · intro stop
    obtain ⟨mode,index⟩ := onLast stop
    obtain ⟨out,head⟩ := final mode
    exact ⟨out,head,index⟩

end TwoTapes.Physical.Preparation
