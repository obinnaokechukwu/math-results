module
public import WindowTexOriginalLaterDirectActuallyReachesFinalHomes
public import WindowTexActualLaterDirectNextAllocatedSlotFullMaterialFromLowChart
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalLaterDirectBothMeasuredBranchesWithCustody

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalLaterDirectActuallyReachesFinalHomesFromLowChart {q a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool) (c : Configuration 2 a b)
    (entry : c.state=0) (D Bc arithmeticLow : Int)
    (atB : c.headB=D) (span : D≤Bc-1)
    (u j K m : Nat) (pos : 0<u) (width : 0<K*m)
    (high : arithmeticLow+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w := c.tapeB (arithmeticLow+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex : texSlotCounterValue u (fun i=>F.digit (c.tapeB (arithmeticLow+Int.ofNat i)))=j)
    (allocatedBase : Int) (allocated : Configuration q a b)
    (low : Fin a → Bool)
    (paintedLow : ∀ i<2^u,∀ t<K*m,low (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))=decide (t=0))
    (atA : c.headA=allocatedBase+Int.ofNat (j*(K*m)))
    (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB counterWrite : Int → Prop) (ownA : ownsA c.headA)
    (corridor : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (arithmeticLow+Int.ofNat i) ∧ counterWrite (arithmeticLow+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedBase+Int.ofNat (i*(K*m)+t)))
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
    let _nextA := allocatedBase+Int.ofNat ((j+1)*(K*m))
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
    texActualLaterDirectNextAllocatedSlotFullMaterialFromLowChart F guide c entry D Bc arithmeticLow atB span
      u j K m pos width high rightChart ruler actualIndex allocatedBase allocated low paintedLow atA guideHeld ownsA ownsB counterWrite ownA corridor arith wholeLease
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

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalLaterDirectBothMeasuredBranchesWithCustodyFromLowChart {q a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool) (c : Configuration 2 a b)
    (entry : c.state=0) (D Bc arithmeticLow : Int)
    (atB : c.headB=D) (span : D≤Bc-1)
    (u j K m : Nat) (pos : 0<u) (width : 0<K*m)
    (high : arithmeticLow+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w := c.tapeB (arithmeticLow+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex : texSlotCounterValue u (fun i=>F.digit (c.tapeB (arithmeticLow+Int.ofNat i)))=j)
    (allocatedBase : Int) (allocated : Configuration q a b)
    (low : Fin a → Bool)
    (paintedLow : ∀ i<2^u,∀ t<K*m,low (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))=decide (t=0))
    (atA : c.headA=allocatedBase+Int.ofNat (j*(K*m)))
    (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB counterWrite : Int → Prop) (ownA : ownsA c.headA)
    (corridor : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (arithmeticLow+Int.ofNat i) ∧ counterWrite (arithmeticLow+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedBase+Int.ofNat (i*(K*m)+t)))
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
    let T := phaseSpliceTable counter (texOriginalResumeNextSlotLowTable low) more (0 : Fin 3)
    let _R := run T (phaseSpliceOldCfg 3 seed)
    let seekHomes := phaseSpliceTable (texOriginalWritebackParkedALeftTable homeA)
      (texOriginalWritebackParkedBLeftTable (fun w=>homeB (F.oldWord w))) (1 : Fin 2) (0 : Fin 2)
    let launch := phaseSpliceOldMode 2 (0 : Fin 2)
    let done := phaseSpliceNewMode 2 (1 : Fin 2)
    let finalTable := phaseSpliceTable T seekHomes (phaseSpliceOldMode 3 last) launch
    let S := run finalTable (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 3 seed))
    let homeTime := (c.headA-A1).toNat+1+((arithmeticLow-Bp).toNat+1)
    let nextA := allocatedBase+Int.ofNat ((j+1)*(K*m))
    j<2^u ∧ y.tapeA=c.tapeA ∧
    (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠arithmeticLow+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (∀ i<u,let w := y.tapeB (arithmeticLow+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    (j+1<2^u →
      S (clock+(1+K*m))=⟨phaseSpliceOldMode 4 (phaseSpliceNewMode 12 (2:Fin 3)),y.tapeA,y.tapeB,nextA,arithmeticLow⟩ ∧
      texSlotCounterValue u (fun i=>F.digit (y.tapeB (arithmeticLow+Int.ofNat i)))=j+1 ∧
      (∀ t≤clock+(1+K*m),ownsA (S t).headA ∧ ownsB (S t).headB) ∧
      ∀ t<clock+(1+K*m),(S t).state≠phaseSpliceOldMode 4 (phaseSpliceNewMode 12 (2:Fin 3)) ∧
        (S t).state≠phaseSpliceNewMode 15 done) ∧
    (j+1=2^u →
      S (clock+homeTime)=⟨phaseSpliceNewMode 15 done,y.tapeA,y.tapeB,A1,Bp⟩ ∧
      texSlotCounterValue u (fun i=>F.digit (y.tapeB (arithmeticLow+Int.ofNat i)))=0 ∧
      (∀ t≤clock+homeTime,ownsA (S t).headA ∧ ownsB (S t).headB) ∧
      ∀ t<clock+homeTime,(S t).state≠phaseSpliceNewMode 15 done ∧
        (S t).state≠phaseSpliceOldMode 4 (phaseSpliceNewMode 12 (2:Fin 3))) := by
  intro near goLow seek reached counter seed clock more last y T R seekHomes launch done finalTable S homeTime nextA
  obtain ⟨bound,_,_,heldA,heldRaw,heldOutside,marked,_,_,_,_⟩ :=
    texActualLaterDirectStationaryDecisionFullMaterial F guide c entry c.headA D Bc arithmeticLow
      rfl atB span u j pos high rightChart ruler actualIndex ownsA ownsB counterWrite ownA corridor arith
  refine ⟨bound,heldA,heldRaw,heldOutside,marked,?_,?_⟩
  · intro small
    obtain ⟨prefRun,_,noLast,_,_,_,_,_,onMore,_⟩ :=
      texActualLaterDirectNextAllocatedSlotFullMaterialFromLowChart F guide c entry D Bc arithmeticLow atB span
        u j K m pos width high rightChart ruler actualIndex allocatedBase allocated low paintedLow atA guideHeld ownsA ownsB counterWrite ownA corridor arith wholeLease
    obtain ⟨out,index,visits,firstNext⟩ := onMore small
    obtain ⟨_,_,_,_,_,_,_,_,_,hits,_⟩ :=
      texActualLaterDirectStationaryDecisionFullMaterial F guide c entry c.headA D Bc arithmeticLow
        rfl atB span u j pos high rightChart ruler actualIndex ownsA ownsB counterWrite ownA corridor arith
    have moreHit := (hits small).1
    have moreEarly (t : Nat) (ht : t<clock) : (run counter seed t).state≠more :=
      (by
        obtain ⟨_,_,_,_,_,_,_,_,h,_,_⟩ :=
          texActualLaterDirectStationaryDecisionFullMaterial F guide c entry c.headA D Bc arithmeticLow
            rfl atB span u j pos high rightChart ruler actualIndex ownsA ownsB counterWrite ownA corridor arith
        exact (h t ht).1)
    obtain ⟨_,after⟩ := runPhaseSpliceAtFirst counter (texOriginalResumeNextSlotLowTable low)
      more (0:Fin 3) seed clock moreHit moreEarly
    have noFinalGate (t : Nat) (cap : t≤clock+(1+K*m)) : (R t).state≠phaseSpliceOldMode 3 last := by
      by_cases oldTime : t<clock
      · exact noLast t oldTime
      · by_cases eq : t=clock
        · subst t
          have atClock : R clock=phaseSpliceOldCfg 3 (run counter seed clock) := prefRun clock le_rfl
          rw [atClock]
          intro bad
          have v : (run counter seed clock).state.val=last.val := congrArg (fun z:Fin 15=>z.val) bad
          have same : (run counter seed clock).state=last := Fin.ext v
          have clash : more=last := moreHit.symm.trans same
          exact (by decide : (phaseSpliceNewMode 6 (4:Fin 6))≠phaseSpliceNewMode 6 (5:Fin 6)) clash
        · let i := t-clock-1
          have time : clock+(i+1)=t := by dsimp [i]; omega
          have p := after i
          rw [time] at p
          have typed : R t=phaseSpliceNewCfg 12 (run (texOriginalResumeNextSlotLowTable low) (phaseSpliceView (0:Fin 3) y) (i+1)) := p
          rw [typed]
          intro bad
          have val := congrArg Fin.val bad
          change 12+(run (texOriginalResumeNextSlotLowTable low) (phaseSpliceView (0:Fin 3) y) (i+1)).state.val=last.val at val
          have bound := last.isLt
          omega
    have lift (t : Nat) (cap : t≤clock+(1+K*m)) : S t=phaseSpliceOldCfg 4 (R t) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        let x := R t
        change step finalTable (S t)=phaseSpliceOldCfg 4 (step T x)
        rw [ih (by omega)]
        have inside : (phaseSpliceOldMode 4 x.state).val<15 := x.state.isLt
        have index : (⟨(phaseSpliceOldMode 4 x.state).val,inside⟩ : Fin 15)=x.state := Fin.ext rfl
        have row : finalTable (phaseSpliceOldMode 4 x.state) (x.tapeA x.headA) (x.tapeB x.headB)=
            let r := T x.state (x.tapeA x.headA) (x.tapeB x.headB)
            ⟨phaseSpliceOldMode 4 r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
          unfold finalTable phaseSpliceTable
          rw [dite_eq_left inside]
          dsimp only
          rw [index,ite_eq_right (noFinalGate t (by omega))]
        unfold step phaseSpliceOldCfg
        dsimp only at row ⊢
        rw [row]
    refine ⟨?_,index,?_,?_⟩
    · have result : R (clock+(1+K*m))=⟨phaseSpliceNewMode 12 (2:Fin 3),y.tapeA,y.tapeB,nextA,arithmeticLow⟩ := out
      rw [lift _ le_rfl,result]
      rfl
    · intro t ht
      rw [lift t ht]
      exact visits t ht
    · intro t ht
      rw [lift t (Nat.le_of_lt ht)]
      constructor
      · intro eq
        have v : (R t).state.val=(phaseSpliceNewMode 12 (2:Fin 3)).val := congrArg (fun z:Fin 19=>z.val) eq
        exact firstNext t ht (Fin.ext v)
      · intro eq
        have v := congrArg Fin.val eq
        change (R t).state.val=15+done.val at v
        have bound := (R t).state.isLt
        omega
  · intro lastIndex
    obtain ⟨_,first,terminal,visits,index⟩ :=
      texOriginalLaterDirectActuallyReachesFinalHomesFromLowChart F guide c entry D Bc arithmeticLow atB span
        u j K m pos width high rightChart ruler actualIndex allocatedBase allocated low paintedLow atA guideHeld ownsA ownsB counterWrite ownA corridor arith wholeLease
        lastIndex A1 Bp maxA maxB aRange bRange homeA homeB aChart bChart aLease bLease
    obtain ⟨pre,_,noLast,_,_,_,_,_,_,onLast⟩ :=
      texActualLaterDirectNextAllocatedSlotFullMaterialFromLowChart F guide c entry D Bc arithmeticLow atB span
        u j K m pos width high rightChart ruler actualIndex allocatedBase allocated low paintedLow atA guideHeld ownsA ownsB counterWrite ownA corridor arith wholeLease
    obtain ⟨hit,_,_⟩ := onLast lastIndex
    obtain ⟨prefRun,after⟩ := runPhaseSpliceAtFirst T seekHomes (phaseSpliceOldMode 3 last) launch
      (phaseSpliceOldCfg 3 seed) clock hit noLast
    refine ⟨terminal,index,visits,fun t ht=>⟨first t ht,?_⟩⟩
    by_cases oldTime : t≤clock
    · have s0 : S t=phaseSpliceOldCfg 4 (R t) := prefRun t oldTime
      have r0 : R t=phaseSpliceOldCfg 3 (run counter seed t) := pre t oldTime
      rw [s0,r0]
      intro eq
      have v := congrArg Fin.val eq
      change (run counter seed t).state.val=12+2 at v
      have bound := (run counter seed t).state.isLt
      omega
    · let i := t-clock-1
      have time : clock+(i+1)=t := by dsimp [i]; omega
      have h := after i
      rw [time] at h
      have typed : S t=phaseSpliceNewCfg 15 (run seekHomes (phaseSpliceView launch (R clock)) (i+1)) := h
      rw [typed]
      intro eq
      have v := congrArg Fin.val eq
      change 15+(run seekHomes (phaseSpliceView launch (R clock)) (i+1)).state.val=12+2 at v
      omega

end TwoTapes.Physical.Preparation
