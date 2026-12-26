module
public import WindowTexOriginalActualAllocatorCounterToNavEveryPrefix
public import WindowTexOriginalActualAllocatorPostNavEveryPrefix
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texFrameSlotsCycleClock {q a b : Nat} (T : Table q a b)
    (seed : Configuration q a b) (first later : Nat) :
    run T seed (first+later)=run T (run T seed first) later := by
  induction later with
  | zero => rfl
  | succ later ih => exact congrArg (step T) ih

/-- A genuine consecutive slot on the same fixed cyclic table: pay the
mutable arithmetic counter, high seek, all K exact navigation passes,
and last exit or the two real reanchors. The short guide components
read through the protected word lens and survive the counter's writes. -/
theorem texFrameSlotsOneActualCyclicSlotWithVisits {a b raw old : Nat} (K : Nat) (g : Fin 2)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (lo hi : Fin raw → Bool) (oldA : Fin a → Fin old)
    (preserveFirst : ∀ x l h, oldA (putFirst x l h)=oldA x)
    (preserveLater : ∀ x l h, oldA (putLater x l h)=oldA x)
    (c : Configuration 6 a b) (u j m : Nat) (uPos : 0<u)
    (mPos : 0<m) (kPos : 0<K) (start : c.state=0) (valid : j<2^u)
    (B0 : Int) (aligned : c.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1))
    (index : texSlotCounterValue u (fun i => F.digit (c.tapeB (c.headB+Int.ofNat i)))=j)
    (ownsA ownsB navA scratchB : Int → Prop)
    (leaseA : ∀ i<K*m, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (B0+Int.ofNat i))
    (arithLease : ∀ i<u, ownsB (c.headB+Int.ofNat i) ∧ scratchB (c.headB+Int.ofNat i))
    (arithMarks : ∀ i<u, let w := c.tapeB (c.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (shortRuler : ∀ i<m, let w := F.oldWord (c.tapeB (B0+Int.ofNat i))
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (nextLease : j+1<2^u → ownsA (c.headA+Int.ofNat (K*m))) :
    let shortLow := fun w => lo (F.oldWord w)
    let shortHigh := fun w => hi (F.oldWord w)
    let T := texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh
    let R := run T (texFrameSlotsCounterCfg K g c)
    let overflow : Bool := decide (j+1=2^u)
    let v := texFrameSlotsVariant g overflow
    let lead := 2*u+1+u
    let trail := if overflow then 1 else 1+(if K%2=0 then 1 else m)+u
    let y := R (lead+K*m+trail)
    let paint := if v.val/2=0 then putFirst else putLater
    y.state=(if overflow then texFrameSlotsPaidStop K else texFrameSlotsCounterMode K 1 0) ∧
    y.headA=(if overflow then c.headA+Int.ofNat (K*m-1) else c.headA+Int.ofNat (K*m)) ∧
    y.headB=(if overflow then texSlotKNavAnchor B0 m K else c.headB) ∧
    (∀ i<K*m, let z := c.headA+Int.ofNat i
      y.tapeA z=paint (c.tapeA z) (decide (i=0)) (decide (i+1=K*m))) ∧
    (∀ z, oldA (y.tapeA z)=oldA (c.tapeA z)) ∧
    (∀ z, (∀ i<K*m, z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    (∀ z, F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z, (∀ i<u, z≠c.headB+Int.ofNat i) → y.tapeB z=c.tapeB z) ∧
    (∀ i<u, let w := y.tapeB (c.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i => F.digit (y.tapeB (c.headB+Int.ofNat i)))=
      (if overflow then 0 else j+1) ∧
    (∀ t≤lead+K*m+trail,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro shortLow shortHigh T R overflow v lead trail y paint
  have kmPos : 0<K*m := Nat.mul_pos kPos mPos
  have headOwned : ownsA c.headA := by
    have first := (leaseA 0 kmPos).1
    change ownsA (c.headA+(0 : Int)) at first
    rw [Int.add_zero] at first
    exact first
  have mounted := texOriginalActualAllocatorCounterToNavEveryPrefix K g F putFirst putLater shortLow shortHigh
    c u j m uPos start B0 aligned index ownsA ownsB scratchB headOwned arithLease arithMarks
  let x := R lead
  let nav : Configuration (K+1) a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  obtain ⟨mountMode,mountA,mountB,mountTapeA,mountProjectB,mountOutsideB,mountMarks,mountValue,counterVisits⟩ := mounted
  have physicalNav : texFrameSlotsNavCfg K v nav=x := by
    change (⟨texFrameSlotsNavMode K v 0,x.tapeA,x.tapeB,x.headA,x.headB⟩ :
      Configuration (texFrameSlotsModeCount K) a b)=x
    rw [← mountMode]
  have guide (i : Nat) (inside : i<m) :
      shortLow (nav.tapeB (B0+Int.ofNat i))=decide (i=0) ∧
      shortHigh (nav.tapeB (B0+Int.ofNat i))=decide (i+1=m) := by
    change lo (F.oldWord (x.tapeB (B0+Int.ofNat i)))=decide (i=0) ∧
      hi (F.oldWord (x.tapeB (B0+Int.ofNat i)))=decide (i+1=m)
    rw [mountProjectB]
    exact shortRuler i inside
  have navLease (i : Nat) (inside : i<K*m) :
      ownsA (nav.headA+Int.ofNat i) ∧ navA (nav.headA+Int.ofNat i) := by
    change ownsA (x.headA+Int.ofNat i) ∧ navA (x.headA+Int.ofNat i)
    rw [mountA]
    exact leaseA i inside
  have measured := texFrameSlotsCyclicMeasuredNav K v F putFirst putLater shortLow shortHigh
    oldA preserveFirst preserveLater nav B0 m kPos mPos rfl mountB guide ownsA ownsB navA navLease leaseB
  let z := R (lead+K*m)
  have take : z=run T (texFrameSlotsNavCfg K v nav) (K*m) :=
    (texFrameSlotsCycleClock T (texFrameSlotsCounterCfg K g c) lead (K*m)).trans
      (congrArg (fun p => run T p (K*m)) physicalNav.symm)
  obtain ⟨_,navEnd,navHeadA,navHeadB,navVisits,navMarks,navProjectA,navOutsideA⟩ := measured
  have zMode : z.state=texFrameSlotsNavMode K v ⟨K,Nat.lt_succ_self K⟩ := by
    rw [take]
    exact navEnd
  have zA : z.headA=c.headA+Int.ofNat (K*m-1) := by
    rw [take]
    exact navHeadA.trans (congrArg (fun a => a+Int.ofNat (K*m-1)) mountA)
  have zB : z.headB=texSlotKNavAnchor B0 m K := by
    rw [take]
    exact navHeadB
  have zVisit : z.tapeB=x.tapeB ∧ ownsA z.headA ∧ ownsB z.headB := by
    rw [take]
    exact navVisits (K*m) (Nat.le_refl _)
  have alignedHigh : B0+Int.ofNat (m-1)=c.headB+Int.ofNat (u-1) := aligned.symm
  have hiZ (i : Nat) (within : i<m) :
      shortHigh (z.tapeB (B0+Int.ofNat i))=decide (i+1=m) := by
    rw [zVisit.1]
    exact (guide i within).2
  have lowZ (i : Nat) (within : i<u) :
      F.lo (z.tapeB (c.headB+Int.ofNat i))=decide (i=0) := by
    rw [zVisit.1]
    exact (mountMarks i within).1
  have edge : c.headA+Int.ofNat (K*m-1)+1=c.headA+Int.ofNat (K*m) := by
    have one : 1≤K*m := kmPos
    have succLast : K*m-1+1=K*m := Nat.sub_add_cancel one
    have castAdd : Int.ofNat (K*m-1+1)=Int.ofNat (K*m-1)+Int.ofNat 1 :=
      Int.natCast_add _ _
    have castSucc : Int.ofNat (K*m-1)+(1 : Int)=Int.ofNat (K*m) :=
      castAdd.symm.trans (congrArg Int.ofNat succLast)
    rw [Int.add_assoc,castSucc]
  have nextA (notLast : overflow=false) : ownsA (z.headA+1) := by
    have notEqual : j+1≠2^u := by
      intro equal
      have yes : overflow=true := decide_eq_true equal
      rw [notLast] at yes
      cases yes
    rw [zA,edge]
    exact nextLease (by omega)
  have paidPost := texOriginalActualAllocatorPostNavEveryPrefix K F putFirst putLater shortLow shortHigh g
    overflow z B0 c.headB m u mPos uPos alignedHigh zMode zB hiZ lowZ ownsA ownsB zVisit.2.1
    zVisit.2.2 nextA leaseB (fun i within => (arithLease i within).1)
  have joined : y=run T z trail :=
    texFrameSlotsCycleClock T (texFrameSlotsCounterCfg K g c) (lead+K*m) trail
  obtain ⟨⟨paidMode,paidHeadA,paidHeadB,paidA,paidB,_,_⟩,postVisits⟩ := paidPost
  have keepA : y.tapeA=z.tapeA := by rw [joined]; exact paidA
  have keepB : y.tapeB=x.tapeB := by rw [joined]; exact paidB.trans zVisit.1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [joined]
    exact paidMode
  · rw [joined,paidHeadA,zA]
    by_cases last : overflow=true
    · rw [ite_eq_left last,ite_eq_left last]
    · rw [ite_eq_right last,ite_eq_right last,edge]
  · rw [joined,paidHeadB,zB]
  · intro i within
    change y.tapeA (c.headA+Int.ofNat i)=paint (c.tapeA (c.headA+Int.ofNat i))
      (decide (i=0)) (decide (i+1=K*m))
    rw [keepA,take]
    have marks := navMarks i within
    change (run T (texFrameSlotsNavCfg K v nav) (K*m)).tapeA (x.headA+Int.ofNat i)=
      paint (x.tapeA (x.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=K*m)) at marks
    rwa [mountA,mountTapeA] at marks
  · intro w
    rw [keepA,take]
    exact (navProjectA w).trans (congrArg (fun tape => oldA (tape w)) mountTapeA)
  · intro w off
    rw [keepA,take]
    have outside : ∀ i<K*m, w≠nav.headA+Int.ofNat i := by
      intro i within
      change w≠x.headA+Int.ofNat i
      rw [mountA]
      exact off i within
    exact (navOutsideA w outside).trans (congrArg (fun tape => tape w) mountTapeA)
  · intro w
    rw [keepB]
    exact mountProjectB w
  · intro w outside
    rw [keepB]
    exact mountOutsideB w outside
  · intro i within
    rw [keepB]
    exact mountMarks i within
  · rw [keepB]
    exact mountValue

  · intro t ht
    by_cases leadTime : t≤lead
    · exact (counterVisits t leadTime).2.2.2
    · by_cases navTime : t≤lead+K*m
      · have cutEq : lead+(t-lead)=t := by omega
        have same : R t=run T (texFrameSlotsNavCfg K v nav) (t-lead) :=
          (congrArg R cutEq.symm).trans ((texFrameSlotsCycleClock T (texFrameSlotsCounterCfg K g c) lead (t-lead)).trans
            (congrArg (fun p=>run T p (t-lead)) physicalNav.symm))
        rw [same]
        exact (navVisits (t-lead) (by omega)).2
      · have cutEq : lead+K*m+(t-(lead+K*m))=t := by omega
        have same : R t=run T z (t-(lead+K*m)) :=
          (congrArg R cutEq.symm).trans (texFrameSlotsCycleClock T (texFrameSlotsCounterCfg K g c) (lead+K*m) (t-(lead+K*m)))
        rw [same]
        exact (postVisits (t-(lead+K*m)) (by omega : t-(lead+K*m)≤trail)).2.2

end TwoTapes.Physical.Preparation
