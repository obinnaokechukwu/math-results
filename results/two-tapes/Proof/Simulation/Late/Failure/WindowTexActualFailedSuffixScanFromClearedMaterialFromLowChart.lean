module
public import WindowTexOriginalFailedSuffixBoundedCountCycleMeasured
public import WindowTexOriginalLaterDirectBothMeasuredBranchesWithCustodyFromLowChart
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalFailedSuffixActuallyFindsStoppedSlotAndIndex
public import WindowTexActualFailedSuffixScanFromClearedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalFailedSuffixBoundedCountCycleMeasuredFromLowChart {q a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (c : Configuration 2 a b)
    (entry : c.state=0) (Bc ALo : Int) (atB : c.headB=ALo) (span : ALo≤Bc-1)
    (u j K m : Nat) (up : 0<u) (width : 0<K*m) (small : j+1<2^u)
    (high : ALo+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,ALo≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex : texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=j)
    (allocatedBase : Int) (allocated : Configuration q a b)
    (low : Fin a→Bool)
    (paintedLow : ∀ i<2^u,∀ t<K*m,low (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))=decide (t=0))
    (atA : c.headA=allocatedBase+Int.ofNat (j*(K*m)))
    (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB counterWrite : Int→Prop) (ownA : ownsA c.headA)
    (corridor : ∀ z,ALo≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedBase+Int.ofNat (i*(K*m)+t)))
    (A1 Bp maxA maxB : Int)
    (aRange : A1≤c.headA ∧ c.headA≤maxA) (bRange : Bp≤ALo ∧ ALo≤maxB)
    (homeA : Fin a→Bool) (homeB : Fin raw→Bool)
    (aChart : ∀ z,A1≤z→z≤maxA→homeA (c.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z→z≤maxB→homeB (F.oldWord (c.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z) (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z) :
    let T := texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB
    let seed := phaseSpliceOldCfg 4 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c)))
    let paid := 4*u+3+K*m
    let R := run T seed
    let y := R paid
    (∀ t<paid,(R t).state≠texOriginalFailedSuffixBoundedCountDone) ∧
    y.state=texOriginalFailedSuffixBoundedCountDone ∧ y.headA=allocatedBase+Int.ofNat ((j+1)*(K*m)) ∧ y.headB=ALo ∧
    y.tapeA=c.tapeA ∧ (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=j+1 ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T seed paid R y
  have branch := texOriginalLaterDirectBothMeasuredBranchesWithCustodyFromLowChart F guide c entry ALo Bc ALo atB span
    u j K m up width high rightChart ruler actualIndex allocatedBase allocated low paintedLow atA guideHeld ownsA ownsB counterWrite ownA corridor arith wholeLease
    A1 Bp maxA maxB aRange bRange homeA homeB aChart bChart aLease bLease
  obtain ⟨_,heldA,heldRaw,heldOutside,marked,more,_⟩ := branch
  obtain ⟨atStop,index,visits,first⟩ := more small
  have clock : ((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)=paid := by
    dsimp [paid]
    have pred : Int.ofNat (u-1)+1=Int.ofNat u := by
      have eq : u-1+1=u := by omega
      have cast:=congrArg Int.ofNat eq
      exact (Int.ofNat_add_ofNat (u-1) 1).trans cast
    have addr1 : (Bc-1)-ALo=Int.ofNat u := by omega
    have addr2 : (Bc-1)-1-ALo=Int.ofNat (u-1) := by omega
    have h₁ : ((Bc-1)-ALo).toNat=u := congrArg Int.toNat addr1
    have h₂ : ((Bc-1)-1-ALo).toNat=u-1 := congrArg Int.toNat addr2
    rw [h₁,h₂]
    omega
  rw [clock] at atStop visits first
  change y=⟨texOriginalFailedSuffixBoundedCountDone,_,_,_,ALo⟩ at atStop
  refine ⟨fun t ht=>(first t ht).1,?_,?_,?_,?_,?_,?_,?_,?_,visits⟩
  · rw [atStop]
  · rw [atStop]
  · rw [atStop]
  · rw [atStop]
    exact heldA
  · rw [atStop]
    exact heldRaw
  · rw [atStop]
    exact heldOutside
  · rw [atStop]
    exact marked
  · rw [atStop]
    exact index

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalFailedSuffixActuallyFindsStoppedSlotAndIndexFromLowChart {q a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool)
    (low homeA stop : Fin a→Bool) (homeB : Fin raw→Bool)
    (guideOld : Fin raw→Bool) (guideFactor : ∀ w,guide w=guideOld (F.oldWord w))
    (c : Configuration 21 a b) (entry : c.state=0)
    (A1 Bp Bc ALo maxA maxB : Int) (atA : c.headA=A1) (atB : c.headB=ALo)
    (u K m stopped : Nat) (up : 0<u) (mp : 0<m) (kp : 0<K) (uScale : u≤2*m)
    (stopLive : stopped<2^u) (high : ALo+Int.ofNat (u-1)=Bc-2) (span : ALo≤Bc-1)
    (actualFlag : ∀ i≤stopped,stop (c.tapeA (A1+Int.ofNat (i*(K*m))))=decide (i=stopped))
    (zeroIndex : texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=0)
    (rightChart : ∀ z,ALo≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (allocatedBase : Int) (allocated : Configuration q a b)
    (paintedLow : ∀ i<2^u,∀ t<K*m,low (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))=decide (t=0))
    (allocBase : allocatedBase=A1) (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (allocMax : maxA=A1+Int.ofNat ((2^u)*(K*m)-1))
    (ownsA ownsB counterWrite : Int→Prop)
    (corridor : ∀ z,ALo≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedBase+Int.ofNat (i*(K*m)+t)))
    (bRange : Bp≤ALo ∧ ALo≤maxB)
    (aChart : ∀ z,A1≤z→z≤maxA→homeA (c.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z→z≤maxB→homeB (F.oldWord (c.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z) (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z) :
    let T := texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB
    let cyclePaid := 1+(4*u+3+K*m)
    let R := run T c
    let paid := stopped*cyclePaid+1
    let y := R paid
    (∀ t<paid,(R t).state≠1) ∧ y.state=1 ∧ y.headA=A1+Int.ofNat (stopped*(K*m)) ∧ y.headB=ALo ∧
    y.tapeA=c.tapeA ∧ (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=stopped ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    paid≤(2^u)*((K+12)*m)+1 := by
  intro T cyclePaid R paid y
  have width : 0<K*m := Nat.mul_pos kp mp
  have compose (s t : Nat) : R (s+t)=run T (R s) t := by
    induction t with
    | zero=>rfl
    | succ t ih=>
      change step T (R (s+t))=step T (run T (R s) t)
      rw [ih]
  have ownSlot (i : Nat) (hi : i<2^u) : ownsA (A1+Int.ofNat (i*(K*m))) := by
    simpa only [allocBase,Nat.add_zero] using wholeLease i hi 0 width
  have ownLow : ownsB ALo := by
    have h:=(arith 0 up).1
    change ownsB (ALo+0) at h
    rw [Int.add_zero] at h
    exact h
  have slotRange (i : Nat) (hi : i<2^u) :
      A1≤A1+Int.ofNat (i*(K*m)) ∧ A1+Int.ofNat (i*(K*m))≤maxA := by
    have h : (i+1)*(K*m)≤(2^u)*(K*m) := Nat.mul_le_mul_right (K*m) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    have bound : i*(K*m)≤(2^u)*(K*m)-1 := by omega
    have cast : Int.ofNat (i*(K*m))≤Int.ofNat ((2^u)*(K*m)-1) := Int.ofNat_le.mpr bound
    rw [allocMax]
    exact ⟨by have nn : 0≤Int.ofNat (i*(K*m)) := Int.natCast_nonneg _; omega,by omega⟩
  have prefixes (i : Nat) (hi : i≤stopped) :
      let x := R (i*cyclePaid)
      x.state=0 ∧ x.headA=A1+Int.ofNat (i*(K*m)) ∧ x.headB=ALo ∧ x.tapeA=c.tapeA ∧
      (∀ z,F.oldWord (x.tapeB z)=F.oldWord (c.tapeB z)) ∧
      (∀ z,(∀ d<u,z≠ALo+Int.ofNat d)→x.tapeB z=c.tapeB z) ∧
      (∀ d<u,let w:=x.tapeB (ALo+Int.ofNat d)
        F.lo w=decide (d=0) ∧ F.hi w=decide (d+1=u)) ∧
      texSlotCounterValue u (fun d=>F.digit (x.tapeB (ALo+Int.ofNat d)))=i ∧
      (∀ t≤i*cyclePaid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
      (∀ t<i*cyclePaid,(R t).state≠1) := by
    induction i with
    | zero =>
      dsimp only
      simp only [Nat.zero_mul]
      have a0 : (R 0).headA=A1+Int.ofNat 0 := by
        change c.headA=A1+0
        rw [Int.add_zero]
        exact atA
      refine ⟨entry,a0,atB,rfl,fun _=>rfl,fun _ _=>rfl,ruler,zeroIndex,?_,?_⟩
      · intro t ht
        have eq : t=0 := by omega
        subst t
        have h:=ownSlot 0 (by omega : 0<2^u)
        rw [Nat.zero_mul] at h
        change ownsA (A1+0) at h
        rw [Int.add_zero] at h
        exact ⟨atA.symm ▸ h,atB.symm ▸ ownLow⟩
      · intro t ht
        omega
    | succ i ih =>
      obtain ⟨mode,a,b,heldA,oldB,outside,rulerNow,index,priorVisits,priorFirst⟩ := ih (by omega)
      let x := R (i*cyclePaid)
      let localView := phaseSpliceView (0:Fin 2) x
      have slotLive : i+1<2^u := lt_of_le_of_lt hi stopLive
      have flag : stop (x.tapeA x.headA)=false := by
        rw [heldA,a,actualFlag i (by omega)]
        exact decide_eq_false (by omega)
      have nextChart (z : Int) (loZ : ALo≤z) (hiZ : z≤Bc-1) : guide (localView.tapeB z)=decide (z=Bc-1) := by
        change guide (x.tapeB z)=_
        rw [guideFactor,oldB,←guideFactor]
        exact rightChart z loZ hiZ
      have lA : localView.headA=allocatedBase+Int.ofNat (i*(K*m)) := by rw [allocBase]; exact a
      have lRange : A1≤localView.headA ∧ localView.headA≤maxA := by
        change A1≤x.headA ∧ x.headA≤maxA
        rw [a]
        exact slotRange i (by omega)
      have aNow (z : Int) (loZ : A1≤z) (hiZ : z≤maxA) : homeA (localView.tapeA z)=decide (z=A1) := by
        change homeA (x.tapeA z)=_
        rw [heldA]
        exact aChart z loZ hiZ
      have bNow (z : Int) (loZ : Bp≤z) (hiZ : z≤maxB) : homeB (F.oldWord (localView.tapeB z))=decide (z=Bp) := by
        change homeB (F.oldWord (x.tapeB z))=_
        rw [oldB]
        exact bChart z loZ hiZ
      have guideNow (z : Int) : low (localView.tapeA z)=low (allocated.tapeA z) := by
        change low (x.tapeA z)=_
        rw [heldA]
        exact guideHeld z
      have own : ownsA localView.headA := by
        change ownsA x.headA
        rw [a]
        exact ownSlot i (by omega)
      let seed := phaseSpliceOldCfg 4 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 localView)))
      let bank := texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB
      let clock := 4*u+3+K*m
      let stopCfg := run bank seed clock
      obtain ⟨early,hit,aEnd,bEnd,aHeld,oldHeld,outHeld,newRuler,newIndex,visits⟩ :=
        texOriginalFailedSuffixBoundedCountCycleMeasuredFromLowChart F guide localView rfl Bc ALo b span u i K m up width slotLive high nextChart
          rulerNow index allocatedBase allocated low paintedLow lA guideNow
          ownsA ownsB counterWrite own corridor arith wholeLease A1 Bp maxA maxB lRange bRange homeA homeB aNow bNow aLease bLease
      have xSeed : x=⟨0,seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩ := by
        have xm : x.state=0 := mode
        have eta : x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by cases x; rfl
        calc
          x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := eta
          _=⟨0,seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩ := by
            change (⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 21 _ _)=
              ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
            rw [xm]
      obtain ⟨mounted,mountEnd,mountFirst⟩ := texOriginalFailedSuffixBoundedFlagCountMountCycle F guide low homeA stop homeB
        seed rfl flag clock (by omega) early hit
      have cycleEnd : run T x cyclePaid=⟨0,stopCfg.tapeA,stopCfg.tapeB,stopCfg.headA,stopCfg.headB⟩ := by
        rw [xSeed]
        exact mountEnd
      have cycleFirst (t : Nat) (ht : t<cyclePaid) : (run T x t).state≠1 := by
        rw [xSeed]
        exact mountFirst t ht
      have cycleVisits (t : Nat) (ht : t≤cyclePaid) : ownsA (run T x t).headA ∧ ownsB (run T x t).headB := by
        by_cases zero : t=0
        · subst t
          exact ⟨own,b.symm ▸ ownLow⟩
        · by_cases endTick : t=cyclePaid
          · subst t
            rw [cycleEnd]
            exact visits clock le_rfl
          · have lt : t-1<clock := by dsimp [cyclePaid,clock] at *; omega
            have eq : t=1+(t-1) := by omega
            rw [xSeed,eq,mounted (t-1) lt]
            exact visits _ (Nat.le_of_lt lt)
      have time : (i+1)*cyclePaid=i*cyclePaid+cyclePaid := Nat.succ_mul _ _
      have endRun : R ((i+1)*cyclePaid)=⟨0,stopCfg.tapeA,stopCfg.tapeB,stopCfg.headA,stopCfg.headB⟩ := by
        rw [time,compose]
        exact cycleEnd
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [endRun]
      · rw [endRun]
        exact aEnd.trans (by rw [allocBase])
      · rw [endRun]
        exact bEnd
      · rw [endRun]
        exact aHeld.trans heldA
      · intro z
        rw [endRun]
        exact (oldHeld z).trans (oldB z)
      · intro z hz
        rw [endRun]
        exact (outHeld z hz).trans (outside z hz)
      · rw [endRun]
        exact newRuler
      · rw [endRun]
        exact newIndex
      · intro t ht
        by_cases before : t≤i*cyclePaid
        · exact priorVisits t before
        · have tt : i*cyclePaid+(t-i*cyclePaid)=t := by omega
          rw [←tt,compose]
          exact cycleVisits _ (by omega)
      · intro t ht
        by_cases before : t<i*cyclePaid
        · exact priorFirst t before
        · have tt : i*cyclePaid+(t-i*cyclePaid)=t := by omega
          rw [←tt,compose]
          exact cycleFirst _ (by omega)
  obtain ⟨mode,a,b,heldA,oldB,outside,rulerEnd,index,visits,first⟩ := prefixes stopped le_rfl
  let x := R (stopped*cyclePaid)
  have stopTrue : stop (x.tapeA x.headA)=true := by
    rw [heldA,a,actualFlag stopped le_rfl]
    exact decide_eq_true rfl
  have finish : y=⟨1,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by
    dsimp [y,paid]
    rw [compose]
    exact texOriginalFailedSuffixBoundedFlagCountStops F guide low homeA stop homeB x mode stopTrue
  have cycleCap := texOriginalFailedSuffixBoundedCountCycleCost K m u mp uScale
  have totalCap : stopped*cyclePaid≤(2^u)*((K+12)*m) :=
    (Nat.mul_le_mul_right cyclePaid (Nat.le_of_lt stopLive)).trans
      (Nat.mul_le_mul_left (2^u) cycleCap)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by dsimp [paid]; omega⟩
  · intro t ht
    by_cases old : t<stopped*cyclePaid
    · exact first t old
    · have eq : t=stopped*cyclePaid := by dsimp [paid] at ht; omega
      rw [eq,mode]
      decide
  · rw [finish]
  · rw [finish]
    exact a
  · rw [finish]
    exact b
  · rw [finish]
    exact heldA
  · rw [finish]
    exact oldB
  · rw [finish]
    exact outside
  · rw [finish]
    exact rulerEnd
  · rw [finish]
    exact index
  · intro t ht
    by_cases old : t≤stopped*cyclePaid
    · exact visits t old
    · have eq : t=paid := by dsimp [paid] at *; omega
      rw [eq]
      change ownsA y.headA ∧ ownsB y.headB
      exact ⟨by rw [finish,a]; exact ownSlot stopped stopLive,by rw [finish,b]; exact ownLow⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualFailedSuffixScanFromClearedMaterialFromLowChart {q a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool)
    (low homeA stop : Fin a→Bool) (homeB : Fin raw→Bool)
    (guideOld : Fin raw→Bool) (guideFactor : ∀ w,guide w=guideOld (F.oldWord w))
    (c : Configuration 2 a b) (entry : c.state=0)
    (A1 Bp Bc ALo maxA maxB : Int) (atA : c.headA=A1) (atB : c.headB=ALo)
    (u K m stopped : Nat) (up : 0<u) (mp : 0<m) (kp : 0<K) (uScale : u≤2*m)
    (stopLive : stopped<2^u) (high : ALo+Int.ofNat (u-1)=Bc-2) (span : ALo≤Bc-1)
    (actualFlag : ∀ i≤stopped,stop (c.tapeA (A1+Int.ofNat (i*(K*m))))=decide (i=stopped))
    (rightChart : ∀ z,ALo≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (allocatedBase : Int) (allocated : Configuration q a b)
    (paintedLow : ∀ i<2^u,∀ t<K*m,low (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))=decide (t=0))
    (allocBase : allocatedBase=A1) (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (allocMax : maxA=A1+Int.ofNat ((2^u)*(K*m)-1))
    (ownsA ownsB counterWrite : Int→Prop)
    (corridor : ∀ z,ALo≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedBase+Int.ofNat (i*(K*m)+t)))
    (bRange : Bp≤ALo ∧ ALo≤maxB)
    (aChart : ∀ z,A1≤z→z≤maxA→homeA (c.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z→z≤maxB→homeB (F.oldWord (c.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z) (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z) :
    let clear:=texActualFailedSuffixClearRewindTableMaterial (a:=a) F
    let clearSeed:=phaseSpliceOldCfg 2 c
    let clearPaid:=u+u
    let cleared:=run clear clearSeed clearPaid
    let scanSeed:=phaseSpliceView (0:Fin 21) cleared
    let T:=texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB
    let cyclePaid:=1+(4*u+3+K*m)
    let R:=run T scanSeed
    let paid:=stopped*cyclePaid+1
    let y:=R paid
    (∀ t<clearPaid,(run clear clearSeed t).state≠phaseSpliceNewMode 2 (1:Fin 2)) ∧
    cleared.state=phaseSpliceNewMode 2 (1:Fin 2) ∧
    (∀ t≤clearPaid,ownsA (run clear clearSeed t).headA ∧ ownsB (run clear clearSeed t).headB) ∧
    (∀ t<paid,(R t).state≠1) ∧ y.state=1 ∧ y.headA=A1+Int.ofNat (stopped*(K*m)) ∧ y.headB=ALo ∧
    y.tapeA=c.tapeA ∧ (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=stopped ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    paid≤(2^u)*((K+12)*m)+1 := by
  intro clear clearSeed clearPaid cleared scanSeed T cyclePaid R paid y
  have ownsA1:ownsA c.headA := by
    rw [atA]
    exact aLease A1 le_rfl (by rw [allocMax]; have nn:(0:Int)≤Int.ofNat ((2^u)*(K*m)-1):=Int.ofNat_le.mpr (Nat.zero_le _); omega)
  obtain ⟨clearEarly,clearHit,clearHeadA,clearHeadB,clearA,clearFields,clearExt,zero,clearVisits⟩:=
    texActualFailedSuffixClearRewindMeasuredMaterial F c entry u up
      (fun i hi=>by rw [atB]; exact ruler i hi) ownsA ownsB counterWrite ownsA1
      (fun i hi=>by rw [atB]; exact arith i hi)
  have sameA:scanSeed.tapeA=c.tapeA := clearA
  have sameOld (z:Int):F.oldWord (scanSeed.tapeB z)=F.oldWord (c.tapeB z) := (clearFields z).1
  have flags (i:Nat) (hi:i≤stopped):stop (scanSeed.tapeA (A1+Int.ofNat (i*(K*m))))=decide (i=stopped) := by
    rw [sameA]; exact actualFlag i hi
  have zeroNow:texSlotCounterValue u (fun i=>F.digit (scanSeed.tapeB (ALo+Int.ofNat i)))=0 := by
    rw [←atB]; exact zero
  have rightNow (z:Int) (lo:ALo≤z) (hi:z≤Bc-1):guide (scanSeed.tapeB z)=decide (z=Bc-1) := by
    rw [guideFactor,sameOld,←guideFactor]
    exact rightChart z lo hi
  have rulerNow (i:Nat) (hi:i<u):let w:=scanSeed.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u) := by
    intro w
    have held:=clearFields (ALo+Int.ofNat i)
    exact ⟨held.2.1.trans (ruler i hi).1,held.2.2.trans (ruler i hi).2⟩
  obtain ⟨early,hit,headA,headB,outA,outOld,outExt,marks,value,visits,cost⟩:=
    texOriginalFailedSuffixActuallyFindsStoppedSlotAndIndexFromLowChart F guide low homeA stop homeB guideOld guideFactor scanSeed rfl
      A1 Bp Bc ALo maxA maxB (clearHeadA.trans atA) (clearHeadB.trans atB)
      u K m stopped up mp kp uScale stopLive high span flags zeroNow rightNow rulerNow
      allocatedBase allocated paintedLow allocBase
      (fun z=>by rw [sameA]; exact guideHeld z) allocMax ownsA ownsB counterWrite corridor arith wholeLease bRange
      (fun z lo hi=>by rw [sameA]; exact aChart z lo hi)
      (fun z lo hi=>by rw [sameOld]; exact bChart z lo hi) aLease bLease
  refine ⟨clearEarly,clearHit,clearVisits,early,hit,headA,headB,outA.trans sameA,?_,?_,marks,value,visits,cost⟩
  · intro z; exact (outOld z).trans (sameOld z)
  · intro z away
    exact (outExt z away).trans (clearExt z (fun i hi=>by rw [atB]; exact away i hi))

end TwoTapes.Physical.Preparation
