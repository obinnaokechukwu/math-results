module
public import WindowTexOriginalActualAllocatorOneSlotWithVisits
public import WindowTexFixedBFrameSlotsActualConsecutivePrefixes
public import WindowTexOriginalActualAllocatorCyclicEveryPrefixWords
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texActualAllocatorRuntimeSlotVisitsFromPrefix {a b raw old : Nat}
    (K u m j : Nat) (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (lo hi : Fin raw → Bool) (oldA : Fin a → Fin old)
    (keepFirst : ∀ x l h, oldA (putFirst x l h)=oldA x)
    (keepLater : ∀ x l h, oldA (putLater x l h)=oldA x)
    (seed : Configuration 6 a b) (x : Configuration (texFrameSlotsModeCount K) a b)
    (prefixState : TexFrameSlotsRuntimePrefix K u m F oldA seed j x)
    (uPos : 0<u) (mPos : 0<m) (kPos : 0<K) (valid : j<2^u)
    (B0 : Int) (aligned : seed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1))
    (ownsA ownsB navA scratchB : Int → Prop)
    (leaseA : ∀ i<(2^u)*(K*m), ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (B0+Int.ofNat i))
    (arithLease : ∀ i<u, ownsB (seed.headB+Int.ofNat i) ∧ scratchB (seed.headB+Int.ofNat i))
    (shortRuler : ∀ i<m, let w := F.oldWord (seed.tapeB (B0+Int.ofNat i))
      lo w=decide (i=0) ∧ hi w=decide (i+1=m)) :
    let T := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let paid := if j+1=2^u then texFrameSlotsRuntimeLastTicks K u m else texFrameSlotsRuntimeMoreTicks K u m
    ∀ t≤paid, ownsA (run T x t).headA ∧ ownsB (run T x t).headB := by
  intro T paid
  let D:=K*m
  let g:=texFrameSlotsRuntimeGeneration j
  let digitSeed : Configuration 6 a b:=⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  have localExact : texFrameSlotsCounterCfg K g digitSeed=x := by
    change (⟨texFrameSlotsCounterMode K g 0,x.tapeA,x.tapeB,x.headA,x.headB⟩ :
      Configuration (texFrameSlotsModeCount K) a b)=x
    rw [←prefixState.mode]
  have dPos : 0<D := Nat.mul_pos kPos mPos
  have jEnd : (j+1)*D=j*D+D := Nat.succ_mul j D
  have endBound : (j+1)*D≤(2^u)*D := Nat.mul_le_mul_right D (by omega)
  have address (i : Nat) : digitSeed.headA+Int.ofNat i=seed.headA+Int.ofNat (j*D+i) := by
    change x.headA+Int.ofNat i=_
    have sum : Int.ofNat (j*D+i)=Int.ofNat (j*D)+Int.ofNat i := Int.natCast_add _ _
    rw [prefixState.headA,Int.add_assoc,←sum]
  have navGrant (i : Nat) (inside : i<D) :
      ownsA (digitSeed.headA+Int.ofNat i) ∧ navA (digitSeed.headA+Int.ofNat i) := by
    rw [address]
    have h : j*D+i<(j+1)*D := by rw [jEnd]; exact Nat.add_lt_add_left inside _
    exact leaseA _ (Nat.lt_of_lt_of_le h endBound)
  have nextGrant (more : j+1<2^u) : ownsA (digitSeed.headA+Int.ofNat D) := by
    rw [address,←jEnd]
    exact (leaseA _ (Nat.mul_lt_mul_of_pos_right more dPos)).1
  have arithGrant (i : Nat) (within : i<u) :
      ownsB (digitSeed.headB+Int.ofNat i) ∧ scratchB (digitSeed.headB+Int.ofNat i) := by
    change ownsB (x.headB+Int.ofNat i) ∧ scratchB (x.headB+Int.ofNat i)
    rw [prefixState.headB]
    exact arithLease i within
  have arithMarks (i : Nat) (within : i<u) :
      F.lo (digitSeed.tapeB (digitSeed.headB+Int.ofNat i))=decide (i=0) ∧
      F.hi (digitSeed.tapeB (digitSeed.headB+Int.ofNat i))=decide (i+1=u) := by
    change F.lo (x.tapeB (x.headB+Int.ofNat i))=decide (i=0) ∧
      F.hi (x.tapeB (x.headB+Int.ofNat i))=decide (i+1=u)
    rw [prefixState.headB]
    exact prefixState.digits i within
  have incoming : texSlotCounterValue u (fun i => F.digit (digitSeed.tapeB (digitSeed.headB+Int.ofNat i)))=j := by
    change texSlotCounterValue u (fun i => F.digit (x.tapeB (x.headB+Int.ofNat i)))=j
    rw [prefixState.headB]
    exact prefixState.value
  have shortMarks (i : Nat) (within : i<m) :
      lo (F.oldWord (digitSeed.tapeB (B0+Int.ofNat i)))=decide (i=0) ∧
      hi (F.oldWord (digitSeed.tapeB (B0+Int.ofNat i)))=decide (i+1=m) := by
    change lo (F.oldWord (x.tapeB (B0+Int.ofNat i)))=decide (i=0) ∧
      hi (F.oldWord (x.tapeB (B0+Int.ofNat i)))=decide (i+1=m)
    rw [prefixState.projectB]
    exact shortRuler i within
  have charts : digitSeed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1) := by
    change x.headB+Int.ofNat (u-1)=_
    rw [prefixState.headB]
    exact aligned
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visits⟩ := texFrameSlotsOneActualCyclicSlotWithVisits K g F putFirst putLater lo hi oldA keepFirst keepLater
    digitSeed u j m uPos mPos kPos rfl valid B0 charts incoming ownsA ownsB navA scratchB navGrant leaseB
    arithGrant arithMarks shortMarks nextGrant
  intro t ht
  have date : paid=(2*u+1+u)+K*m+(if decide (j+1=2^u) then 1 else 1+(if K%2=0 then 1 else m)+u) := by
    by_cases last : j+1=2^u
    · have flag : decide (j+1=2^u)=true := decide_eq_true last
      change (if j+1=2^u then texFrameSlotsRuntimeLastTicks K u m else texFrameSlotsRuntimeMoreTicks K u m)=_
      rw [ite_eq_left last,flag]
      rfl
    · have flag : decide (j+1=2^u)=false := decide_eq_false last
      change (if j+1=2^u then texFrameSlotsRuntimeLastTicks K u m else texFrameSlotsRuntimeMoreTicks K u m)=_
      rw [ite_eq_right last,flag]
      rfl
  have v := visits t (date ▸ ht)
  change ownsA (run T (texFrameSlotsCounterCfg K g digitSeed) t).headA ∧
    ownsB (run T (texFrameSlotsCounterCfg K g digitSeed) t).headB at v
  rwa [localExact] at v

private theorem texActualAllocatorVisitsAppend {q a b : Nat} (T : Table q a b)
    (seed : Configuration q a b) (first more : Nat) :
    run T seed (first+more)=run T (run T seed first) more := by
  induction more with
  | zero => rfl
  | succ more ih => exact congrArg (step T) ih

theorem texActualAllocatorAllPaidPrefixes {a b raw old : Nat}
    (K u m : Nat) (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (lo hi : Fin raw → Bool) (oldA : Fin a → Fin old)
    (keepFirst : ∀ x l h, oldA (putFirst x l h)=oldA x)
    (keepLater : ∀ x l h, oldA (putLater x l h)=oldA x)
    (seed : Configuration 6 a b) (counterStart : seed.state=0)
    (counterZero : texSlotCounterValue u (fun i => F.digit (seed.tapeB (seed.headB+Int.ofNat i)))=0)
    (arithMarks : ∀ i<u, let y := seed.tapeB (seed.headB+Int.ofNat i)
      F.lo y=decide (i=0) ∧ F.hi y=decide (i+1=u))
    (uPos : 0<u) (mPos : 0<m) (kPos : 0<K)
    (B0 : Int) (aligned : seed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1))
    (ownsA ownsB navA scratchB : Int → Prop)
    (leaseA : ∀ i<(2^u)*(K*m), ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (B0+Int.ofNat i))
    (arithLease : ∀ i<u, ownsB (seed.headB+Int.ofNat i) ∧ scratchB (seed.headB+Int.ofNat i))
    (shortRuler : ∀ i<m, let w := F.oldWord (seed.tapeB (B0+Int.ofNat i))
      lo w=decide (i=0) ∧ hi w=decide (i+1=m)) :
    let T := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let R := run T (texFrameSlotsCounterCfg K 0 seed)
    let paid:=(2^u-1)*texFrameSlotsRuntimeMoreTicks K u m+texFrameSlotsRuntimeLastTicks K u m
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t z,oldA ((R t).tapeA z)=oldA (seed.tapeA z) ∧ F.oldWord ((R t).tapeB z)=F.oldWord (seed.tapeB z)) := by
  intro T R paid
  let d:=texFrameSlotsRuntimeMoreTicks K u m
  let last:=2^u-1
  have countPos : 0<(2:Nat)^u := Nat.two_pow_pos u
  have lastEq : last+1=2^u := by dsimp [last]; omega
  have prefixStates := texFrameSlotsActualEveryRuntimePrefix K u m F putFirst putLater lo hi oldA keepFirst keepLater
    seed counterStart counterZero arithMarks uPos mPos kPos B0 aligned ownsA ownsB navA scratchB leaseA leaseB arithLease shortRuler
  have localVisits (j : Nat) (valid : j<2^u) (t : Nat)
      (ht : t≤(if j+1=2^u then texFrameSlotsRuntimeLastTicks K u m else d)) :
      ownsA (R (j*d+t)).headA ∧ ownsB (R (j*d+t)).headB := by
    have v := texActualAllocatorRuntimeSlotVisitsFromPrefix K u m j F putFirst putLater lo hi oldA keepFirst keepLater
      seed (R (j*d)) (prefixStates j valid) uPos mPos kPos valid B0 aligned ownsA ownsB navA scratchB leaseA leaseB arithLease shortRuler t ht
    have eq : R (j*d+t)=run T (R (j*d)) t :=
      texActualAllocatorVisitsAppend T (texFrameSlotsCounterCfg K 0 seed) (j*d) t
    rw [eq]
    exact v
  have initialVisits : ∀ j≤last,∀ t≤j*d,ownsA (R t).headA ∧ ownsB (R t).headB := by
    intro j bound
    induction j with
    | zero =>
      intro t ht
      have z : t=0 := by simp only [Nat.zero_mul] at ht; omega
      subst t
      have v := localVisits 0 countPos 0 (Nat.zero_le _)
      simpa only [Nat.zero_mul,Nat.zero_add] using v
    | succ j ih =>
      intro t ht
      have jle : j≤last := by omega
      by_cases before : t≤j*d
      · exact ih jle t before
      · have valid : j<2^u := by omega
        have notLast : j+1≠2^u := by omega
        have within : t-j*d≤d := by rw [Nat.succ_mul] at ht; omega
        have v := localVisits j valid (t-j*d) (by rw [ite_eq_right notLast]; exact within)
        have date : j*d+(t-j*d)=t := by omega
        rwa [date] at v
  refine ⟨?_,?_⟩
  · intro t ht
    by_cases before : t≤last*d
    · exact initialVisits last (Nat.le_refl _) t before
    · have valid : last<2^u := by omega
      have within : t-last*d≤texFrameSlotsRuntimeLastTicks K u m := by
        change t≤last*d+texFrameSlotsRuntimeLastTicks K u m at ht
        omega
      have v := localVisits last valid (t-last*d) (by rw [ite_eq_left lastEq]; exact within)
      have date : last*d+(t-last*d)=t := by omega
      rwa [date] at v
  · exact texOriginalActualAllocatorCyclicEveryPrefixWords K F putFirst putLater
      (fun w=>lo (F.oldWord w)) (fun w=>hi (F.oldWord w)) oldA keepFirst keepLater (texFrameSlotsCounterCfg K 0 seed)

end TwoTapes.Physical.Preparation
