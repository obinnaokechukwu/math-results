module
public import WindowTexOriginalFailedSuffixBoundedFlagCountCyclicTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual one-time reconstruction of the stopped slot/index after
window writeback. The genuine separately authored A flag chooses
the terminal; the physical original counter starts at zero and
is advanced on every measured next-slot walk. The slot count is
runtime data, not a finite-state list. The B seeks during this scan
are confined to the real u-cell arithmetic corridor. -/
theorem texOriginalFailedSuffixActuallyFindsStoppedSlotAndIndex {q a b raw : Nat}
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
    (putFirst putLater : Fin a→Bool→Bool→Fin a)
    (allocatedSeed : Configuration 6 a b) (allocated : Configuration q a b)
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (readFirst : ∀ y l h,low (putFirst y l h)=l) (readLater : ∀ y l h,low (putLater y l h)=l)
    (allocBase : allocatedSeed.headA=A1) (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (allocMax : maxA=A1+Int.ofNat ((2^u)*(K*m)-1))
    (ownsA ownsB counterWrite : Int→Prop)
    (corridor : ∀ z,ALo≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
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
      have lA : localView.headA=allocatedSeed.headA+Int.ofNat (i*(K*m)) := by rw [allocBase]; exact a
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
        texOriginalFailedSuffixBoundedCountCycleMeasured F guide localView rfl Bc ALo b span u i K m up width slotLive high nextChart
          rulerNow index putFirst putLater allocatedSeed allocated guides low readFirst readLater lA guideNow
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
