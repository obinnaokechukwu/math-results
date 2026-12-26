module
public import WindowTexActualLaterDirectNextAllocatedSlotFullMaterial
public import WindowTexOriginalWritebackActualBothHomes
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exhausted original counter, not a caller-supplied last bit,
runs the two bounded home seeks after actual stationary writeback.
The B home guide is decoded below the writable arithmetic field. -/
theorem texOriginalLaterDirectActuallyReachesFinalHomes {q a b raw : Nat}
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
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (lastIndex : j+1=2^u)
    (A1 Bp maxA maxB : Int)
    (aRange : A1≤c.headA ∧ c.headA≤maxA)
    (bRange : Bp≤arithmeticLow ∧ arithmeticLow≤maxB)
    (homeA : Fin a → Bool) (homeB : Fin raw → Bool)
    (aChart : ∀ z,A1≤z → z≤maxA → homeA (c.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (c.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z)
    (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z) :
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
    let _nextA := allocatedSeed.headA+Int.ofNat ((j+1)*(K*m))
    let T := phaseSpliceTable counter (texOriginalResumeNextSlotLowTable low) more (0 : Fin 3)
    let R := run T (phaseSpliceOldCfg 3 seed)
    let seekHomes := phaseSpliceTable (texOriginalWritebackParkedALeftTable homeA)
      (texOriginalWritebackParkedBLeftTable (fun w=>homeB (F.oldWord w))) (1 : Fin 2) (0 : Fin 2)
    let launch := phaseSpliceOldMode 2 (0 : Fin 2)
    let done := phaseSpliceNewMode 2 (1 : Fin 2)
    let finalTable := phaseSpliceTable T seekHomes (phaseSpliceOldMode 3 last) launch
    let S := run finalTable (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 3 seed))
    let homeTime := (c.headA-A1).toNat+1+((arithmeticLow-Bp).toNat+1)
    (∀ t≤clock,S t=phaseSpliceOldCfg 4 (R t)) ∧
    (∀ t<clock+homeTime,(S t).state≠phaseSpliceNewMode 15 done) ∧
    S (clock+homeTime)=⟨phaseSpliceNewMode 15 done,y.tapeA,y.tapeB,A1,Bp⟩ ∧
    (∀ t≤clock+homeTime,ownsA (S t).headA ∧ ownsB (S t).headB) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (arithmeticLow+Int.ofNat i)))=0 := by
  intro near goLow seek reached counter seed clock more last y _nextA T R seekHomes launch done finalTable S homeTime
  obtain ⟨prefRun,oldVisits,noLast,headA,headB,holdA,keepB,_,_,onLast⟩ :=
    texActualLaterDirectNextAllocatedSlotFullMaterial F guide c entry D Bc arithmeticLow atB span
      u j K m pos width high rightChart ruler actualIndex putFirst putLater allocatedSeed allocated
      guides low readFirst readLater atA guideHeld ownsA ownsB counterWrite ownA corridor arith wholeLease
  obtain ⟨hit,_,index⟩ := onLast lastIndex
  let x := phaseSpliceView (0 : Fin 2) (R clock)
  have atClock : R clock=phaseSpliceOldCfg 3 y := prefRun clock le_rfl
  have xA : x.headA=c.headA := (congrArg Configuration.headA atClock).trans headA
  have xB : x.headB=arithmeticLow := (congrArg Configuration.headB atClock).trans headB
  have xTapeA : x.tapeA=y.tapeA := congrArg Configuration.tapeA atClock
  have xTapeB : x.tapeB=y.tapeB := congrArg Configuration.tapeB atClock
  have startA : A1≤x.headA ∧ x.headA≤maxA := xA.symm ▸ aRange
  have startB : Bp≤x.headB ∧ x.headB≤maxB := xB.symm ▸ bRange
  have currentA (z : Int) (lo : A1≤z) (hi : z≤maxA) :
      homeA (x.tapeA z)=decide (z=A1) := by
    rw [xTapeA,holdA]
    exact aChart z lo hi
  have currentB (z : Int) (lo : Bp≤z) (hi : z≤maxB) :
      homeB (F.oldWord (x.tapeB z))=decide (z=Bp) := by
    rw [xTapeB,keepB z]
    exact bChart z lo hi
  have measured : ReadOnlyBankRun seekHomes (phaseSpliceOldCfg 2 x) homeTime done A1 Bp ownsA ownsB := by
    have h := texOriginalWritebackActualBothHomes homeA (fun w=>homeB (F.oldWord w)) x rfl
      A1 Bp maxA maxB startA startB currentA currentB ownsA ownsB aLease bLease
    rw [xA,xB] at h
    exact h
  have start : phaseSpliceView launch (R clock)=phaseSpliceOldCfg 2 x := rfl
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst T seekHomes (phaseSpliceOldMode 3 last) launch
    (phaseSpliceOldCfg 3 seed) clock hit noLast
  have suffix (i : Nat) (pos : 0<i) : S (clock+i)=phaseSpliceNewCfg 15
      (run seekHomes (phaseSpliceOldCfg 2 x) i) := by
    have h := post (i-1)
    rw [show i-1+1=i by omega,start] at h
    exact h
  have positive : 0<homeTime := by dsimp [homeTime]; omega
  have terminal : S (clock+homeTime)=⟨phaseSpliceNewMode 15 done,y.tapeA,y.tapeB,A1,Bp⟩ := by
    rw [suffix homeTime positive,measured.2.1]
    change (⟨phaseSpliceNewMode 15 done,x.tapeA,x.tapeB,A1,Bp⟩ : Configuration 19 a b)=_
    rw [xTapeA,xTapeB]
  refine ⟨pre,?_,terminal,?_,index⟩
  · intro t cap eq
    by_cases h : t≤clock
    · have old : S t=phaseSpliceOldCfg 4 (R t) := pre t h
      rw [old] at eq
      have val := congrArg Fin.val eq
      change (R t).state.val=15+done.val at val
      have bound := (R t).state.isLt
      omega
    · let i := t-clock
      have time : clock+i=t := by dsimp [i]; omega
      have small : i<homeTime := by omega
      have r := suffix i (by dsimp [i]; omega)
      rw [time] at r
      rw [r] at eq
      apply measured.1 i small
      apply Fin.ext
      have val := congrArg Fin.val eq
      change 15+(run seekHomes (phaseSpliceOldCfg 2 x) i).state.val=15+done.val at val
      omega
  · intro t cap
    by_cases h : t≤clock
    · have old : S t=phaseSpliceOldCfg 4 (R t) := pre t h
      rw [old]
      exact oldVisits t h
    · let i := t-clock
      have time : clock+i=t := by dsimp [i]; omega
      have r := suffix i (by dsimp [i]; omega)
      rw [time] at r
      rw [r]
      exact measured.2.2 i (by omega)

end TwoTapes.Physical.Preparation
