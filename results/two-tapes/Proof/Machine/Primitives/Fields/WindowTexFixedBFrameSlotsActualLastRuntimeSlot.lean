module
public import WindowTexFixedBFrameSlotsActualConsecutivePrefixes
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The real last counter increments to overflow, pays just the genuine
last slot rather than stepping beyond it, and stops in the controller's
finite halt mode. Both independently leased B charts remain valid. -/
theorem texFrameSlotsActualRunLastSlotFromPrefixWithNewGuide {a b raw old : Nat}
    (K u m j : Nat) (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (lo hi : Fin raw → Bool) (oldA : Fin a → Fin old)
    (keepFirst : ∀ x l h, oldA (putFirst x l h)=oldA x)
    (keepLater : ∀ x l h, oldA (putLater x l h)=oldA x)
    (seed : Configuration 6 a b) (x : Configuration (texFrameSlotsModeCount K) a b)
    (prefixState : TexFrameSlotsRuntimePrefix K u m F oldA seed j x)
    (uPos : 0<u) (mPos : 0<m) (kPos : 0<K) (last : j+1=2^u)
    (B0 : Int) (aligned : seed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1))
    (ownsA ownsB navA scratchB : Int → Prop)
    (leaseA : ∀ i<(2^u)*(K*m), ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (B0+Int.ofNat i))
    (arithLease : ∀ i<u, ownsB (seed.headB+Int.ofNat i) ∧ scratchB (seed.headB+Int.ofNat i))
    (shortRuler : ∀ i<m, let w := F.oldWord (seed.tapeB (B0+Int.ofNat i))
      lo w=decide (i=0) ∧ hi w=decide (i+1=m)) :
    let T := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let y := run T x (texFrameSlotsRuntimeLastTicks K u m)
    y.state=texFrameSlotsPaidStop K ∧
    y.headA=seed.headA+Int.ofNat ((2^u)*(K*m)-1) ∧
    y.headB=texSlotKNavAnchor B0 m K ∧
    (∀ z, oldA (y.tapeA z)=oldA (seed.tapeA z)) ∧
    (∀ z, z<seed.headA ∨ seed.headA+Int.ofNat ((2^u)*(K*m))≤z → y.tapeA z=seed.tapeA z) ∧
    (∀ z, F.oldWord (y.tapeB z)=F.oldWord (seed.tapeB z)) ∧
    (∀ z, (∀ i<u, z≠seed.headB+Int.ofNat i) → y.tapeB z=seed.tapeB z) ∧
    (∀ i<u, let w := y.tapeB (seed.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i => F.digit (y.tapeB (seed.headB+Int.ofNat i)))=0 ∧
    (∀ i<K*m, let z := seed.headA+Int.ofNat (j*(K*m)+i)
      y.tapeA z=(if j=0 then putFirst else putLater) (seed.tapeA z)
        (decide (i=0)) (decide (i+1=K*m))) ∧
    (∀ z, (∀ i<K*m, z≠seed.headA+Int.ofNat (j*(K*m)+i)) →
      y.tapeA z=x.tapeA z) := by
  intro T y
  let D := K*m
  let g := texFrameSlotsRuntimeGeneration j
  let digitSeed : Configuration 6 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  have localExact : texFrameSlotsCounterCfg K g digitSeed=x := by
    change (⟨texFrameSlotsCounterMode K g 0,x.tapeA,x.tapeB,x.headA,x.headB⟩ :
      Configuration (texFrameSlotsModeCount K) a b)=x
    rw [← prefixState.mode]
  have dPos : 0<D := Nat.mul_pos kPos mPos
  have jValid : j<2^u := by omega
  have jEnd : (j+1)*D=j*D+D := Nat.succ_mul j D
  have afterBound : (j+1)*D=(2^u)*D := by rw [last]
  have indexAtStart (i : Nat) : j*D≤j*D+i := Nat.le_add_right _ _
  have indexBeforeNext (i : Nat) (inside : i<D) : j*D+i<(j+1)*D := by
    rw [jEnd]
    exact Nat.add_lt_add_left inside _
  have intAtStart (i : Nat) :
      seed.headA+Int.ofNat (j*D)≤seed.headA+Int.ofNat (j*D+i) :=
    Int.add_le_add_left (Int.ofNat_le.mpr (indexAtStart i)) _
  have intBeforeNext (i : Nat) (inside : i<D) :
      seed.headA+Int.ofNat (j*D+i)<seed.headA+Int.ofNat ((j+1)*D) :=
    Int.add_lt_add_left (Int.ofNat_lt.mpr (indexBeforeNext i inside)) _
  have intNotBeforeBase (i : Nat) : seed.headA≤seed.headA+Int.ofNat (j*D+i) := by
    calc
      seed.headA = seed.headA+0 := (Int.add_zero _).symm
      _ ≤ seed.headA+Int.ofNat (j*D+i) :=
        Int.add_le_add_left (Int.natCast_nonneg _) _
  have intStartBeforeNext :
      seed.headA+Int.ofNat (j*D)≤seed.headA+Int.ofNat ((j+1)*D) := by
    rw [jEnd]
    exact intAtStart D
  have address (i : Nat) : digitSeed.headA+Int.ofNat i=seed.headA+Int.ofNat (j*D+i) := by
    change x.headA+Int.ofNat i=_
    have sum : Int.ofNat (j*D+i)=Int.ofNat (j*D)+Int.ofNat i := Int.natCast_add _ _
    rw [prefixState.headA,Int.add_assoc,← sum]
  have navGrant (i : Nat) (inside : i<D) :
      ownsA (digitSeed.headA+Int.ofNat i) ∧ navA (digitSeed.headA+Int.ofNat i) := by
    rw [address]
    exact leaseA _ ((indexBeforeNext i inside).trans_eq afterBound)
  have nextGrant (impossible : j+1<2^u) : ownsA (digitSeed.headA+Int.ofNat D) := by
    omega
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
  have paid := texFrameSlotsOneActualCyclicSlot K g F putFirst putLater lo hi oldA keepFirst keepLater
    digitSeed u j m uPos mPos kPos rfl jValid B0 charts incoming ownsA ownsB navA scratchB navGrant leaseB
    arithGrant arithMarks shortMarks nextGrant
  have flag : decide (j+1=2^u)=true := decide_eq_true last
  dsimp only at paid
  rw [flag,localExact] at paid
  simp only [ite_true] at paid
  obtain ⟨mode,headA,headB,paintNow,projectA,outsideA,projectB,outsideB,digits,value⟩ := paid
  refine ⟨mode,?_,headB,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have p : y.headA=digitSeed.headA+Int.ofNat (D-1) := headA
    have endIndex : j*D+(D-1)=(2^u)*D-1 := by omega
    rw [p,address,endIndex]
  · intro z
    exact (projectA z).trans (prefixState.projectA z)
  · intro z outside
    have exactOut : z<seed.headA ∨ seed.headA+Int.ofNat ((j+1)*D)≤z := by
      rw [afterBound]
      exact outside
    have oldOut : z<seed.headA ∨ seed.headA+Int.ofNat (j*D)≤z := by
      rcases exactOut with left | right
      · exact Or.inl left
      · exact Or.inr (intStartBeforeNext.trans right)
    have freshOut (i : Nat) (within : i<D) : z≠digitSeed.headA+Int.ofNat i := by
      rw [address]
      rcases exactOut with left | right
      · exact (left.trans_le (intNotBeforeBase i)).ne
      · exact (Int.lt_of_lt_of_le (intBeforeNext i within) right).ne.symm
    exact (outsideA z freshOut).trans (prefixState.outsideA z oldOut)
  · intro z
    exact (projectB z).trans (prefixState.projectB z)
  · intro z outside
    have freshOut (i : Nat) (within : i<u) : z≠digitSeed.headB+Int.ofNat i := by
      change z≠x.headB+Int.ofNat i
      rw [prefixState.headB]
      exact outside i within
    exact (outsideB z freshOut).trans (prefixState.outsideB z outside)
  · intro i within
    have q := digits i within
    change F.lo (y.tapeB (x.headB+Int.ofNat i))=decide (i=0) ∧
      F.hi (y.tapeB (x.headB+Int.ofNat i))=decide (i+1=u) at q
    rwa [prefixState.headB] at q
  · change texSlotCounterValue u (fun i => F.digit (y.tapeB (x.headB+Int.ofNat i)))=0 at value
    rwa [prefixState.headB] at value
  · intro i within
    let z := seed.headA+Int.ofNat (j*D+i)
    have initial : x.tapeA z=seed.tapeA z := prefixState.outsideA z (Or.inr (intAtStart i))
    have physical := paintNow i within
    change y.tapeA (digitSeed.headA+Int.ofNat i)=
      (if (texFrameSlotsVariant g true).val/2=0 then putFirst else putLater)
        (digitSeed.tapeA (digitSeed.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=D)) at physical
    have divider : (texFrameSlotsVariant g true).val/2=g.val := by
      change (2*g.val+1)/2=g.val
      omega
    have first : g.val=0 ↔ j=0 := by
      change (if j=0 then (0 : Fin 2) else (1 : Fin 2)).val=0 ↔ j=0
      by_cases zero : j=0 <;> simp [zero]
    have paintChoice : (if g.val=0 then putFirst else putLater)=
        (if j=0 then putFirst else putLater) := by
      by_cases zero : j=0
      · exact (ite_eq_left (first.mpr zero)).trans (ite_eq_left zero).symm
      · have later : ¬g.val=0 := fun early => zero (first.mp early)
        exact (ite_eq_right later).trans (ite_eq_right zero).symm
    rw [address,divider,paintChoice] at physical
    change y.tapeA z=(if j=0 then putFirst else putLater) (x.tapeA z)
      (decide (i=0)) (decide (i+1=D)) at physical
    rwa [initial] at physical
  · intro w outside
    apply outsideA w
    intro i within
    rw [address]
    exact outside i within
/-- Original last-slot interface, now obtained from the measured local
word writer and its exact exterior fence. -/
theorem texFrameSlotsActualRunLastSlotFromPrefix {a b raw old : Nat}
    (K u m j : Nat) (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (lo hi : Fin raw → Bool) (oldA : Fin a → Fin old)
    (keepFirst : ∀ x l h, oldA (putFirst x l h)=oldA x)
    (keepLater : ∀ x l h, oldA (putLater x l h)=oldA x)
    (seed : Configuration 6 a b) (x : Configuration (texFrameSlotsModeCount K) a b)
    (prefixState : TexFrameSlotsRuntimePrefix K u m F oldA seed j x)
    (uPos : 0<u) (mPos : 0<m) (kPos : 0<K) (last : j+1=2^u)
    (B0 : Int) (aligned : seed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1))
    (ownsA ownsB navA scratchB : Int → Prop)
    (leaseA : ∀ i<(2^u)*(K*m), ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (B0+Int.ofNat i))
    (arithLease : ∀ i<u, ownsB (seed.headB+Int.ofNat i) ∧ scratchB (seed.headB+Int.ofNat i))
    (shortRuler : ∀ i<m, let w := F.oldWord (seed.tapeB (B0+Int.ofNat i))
      lo w=decide (i=0) ∧ hi w=decide (i+1=m)) :
    let T := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let y := run T x (texFrameSlotsRuntimeLastTicks K u m)
    y.state=texFrameSlotsPaidStop K ∧
    y.headA=seed.headA+Int.ofNat ((2^u)*(K*m)-1) ∧
    y.headB=texSlotKNavAnchor B0 m K ∧
    (∀ z, oldA (y.tapeA z)=oldA (seed.tapeA z)) ∧
    (∀ z, z<seed.headA ∨ seed.headA+Int.ofNat ((2^u)*(K*m))≤z → y.tapeA z=seed.tapeA z) ∧
    (∀ z, F.oldWord (y.tapeB z)=F.oldWord (seed.tapeB z)) ∧
    (∀ z, (∀ i<u, z≠seed.headB+Int.ofNat i) → y.tapeB z=seed.tapeB z) ∧
    (∀ i<u, let w := y.tapeB (seed.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i => F.digit (y.tapeB (seed.headB+Int.ofNat i)))=0 := by
  intro T y
  obtain ⟨halt,aHome,bHome,aOld,aOut,bOld,bOut,marks,zero,_,_⟩ :=
    texFrameSlotsActualRunLastSlotFromPrefixWithNewGuide K u m j F putFirst putLater lo hi oldA
      keepFirst keepLater seed x prefixState uPos mPos kPos last B0 aligned ownsA ownsB navA scratchB
      leaseA leaseB arithLease shortRuler
  exact ⟨halt,aHome,bHome,aOld,aOut,bOld,bOut,marks,zero⟩

/-- The runtime arithmetic part and real fixed-K repeated slot costs.
The condition u≤2m includes the original small four-child chart; this
is a cost inequality, not a grant to touch either B chart. -/
theorem texFrameSlotsActualCountedRuntimeTicksBound (K u m : Nat)
    (mPos : 0<m) (arithCost : u≤2*m) :
    (2^u-1)*texFrameSlotsRuntimeMoreTicks K u m + texFrameSlotsRuntimeLastTicks K u m
      ≤ (K+11)*(2^u*m) := by
  let shortPaid := if K%2=0 then 1 else m
  have shortBound : shortPaid≤m := by
    unfold shortPaid
    split
    · omega
    · exact Nat.le_refl _
  have more : texFrameSlotsRuntimeMoreTicks K u m≤(K+11)*m := by
    change (2*u+1+u)+K*m+(1+shortPaid+u)≤(K+11)*m
    rw [Nat.add_mul]
    omega
  have last : texFrameSlotsRuntimeLastTicks K u m≤(K+11)*m := by
    unfold texFrameSlotsRuntimeLastTicks
    rw [Nat.add_mul]
    omega
  have pos : 0<(2:Nat)^u := Nat.pow_pos (by decide)
  calc
    (2^u-1)*texFrameSlotsRuntimeMoreTicks K u m + texFrameSlotsRuntimeLastTicks K u m
        ≤ (2^u-1)*((K+11)*m)+(K+11)*m :=
      Nat.add_le_add (Nat.mul_le_mul_left _ more) last
    _ = (2^u)*((K+11)*m) := by
      have slots : (2^u-1).succ=2^u := Nat.sub_add_cancel (Nat.succ_le_of_lt pos)
      rw [←Nat.succ_mul,slots]
    _ = (K+11)*(2^u*m) := by ac_rfl

end TwoTapes.Physical.Preparation
