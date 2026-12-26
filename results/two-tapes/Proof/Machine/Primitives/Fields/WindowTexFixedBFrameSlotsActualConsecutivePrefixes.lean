module
public import WindowTexFixedBFrameSlotsOneActualCyclicSlot
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texFrameSlotsRuntimeGeneration (j : Nat) : Fin 2 :=
  if j=0 then 0 else 1

def texFrameSlotsRuntimeMoreTicks (K u m : Nat) : Nat :=
  (2*u+1+u)+K*m+(1+(if K%2=0 then 1 else m)+u)

def texFrameSlotsRuntimeLastTicks (K u m : Nat) : Nat :=
  (2*u+1+u)+K*m+1

/-- The actual finite controller denotes the first/later bit, while
the writable independently-authorized B digit bank contains j.
Both positions and all protected projections refer to the original
seed, not a recreated table or a guessed arithmetic reset. -/
structure TexFrameSlotsRuntimePrefix {a b raw old : Nat} (K u m : Nat)
    (F : TexSlotCounterLens b raw) (oldA : Fin a → Fin old)
    (seed : Configuration 6 a b) (j : Nat)
    (x : Configuration (texFrameSlotsModeCount K) a b) : Prop where
  mode : x.state=texFrameSlotsCounterMode K (texFrameSlotsRuntimeGeneration j) 0
  headA : x.headA=seed.headA+Int.ofNat (j*(K*m))
  headB : x.headB=seed.headB
  projectA : ∀ z, oldA (x.tapeA z)=oldA (seed.tapeA z)
  outsideA : ∀ z, z<seed.headA ∨ seed.headA+Int.ofNat (j*(K*m))≤z → x.tapeA z=seed.tapeA z
  projectB : ∀ z, F.oldWord (x.tapeB z)=F.oldWord (seed.tapeB z)
  outsideB : ∀ z, (∀ i<u, z≠seed.headB+Int.ofNat i) → x.tapeB z=seed.tapeB z
  digits : ∀ i<u, let y := x.tapeB (seed.headB+Int.ofNat i)
    F.lo y=decide (i=0) ∧ F.hi y=decide (i+1=u)
  value : texSlotCounterValue u (fun i => F.digit (x.tapeB (seed.headB+Int.ofNat i)))=j

private theorem texFrameSlotsRuntimeAppend {q a b : Nat} (T : Table q a b)
    (seed : Configuration q a b) (first later : Nat) :
    run T seed (first+later)=run T (run T seed first) later := by
  induction later with
  | zero => rfl
  | succ later ih => exact congrArg (step T) ih

/-- An actual nonlast slot preserves the stronger bounded physical
prefix and advances the real runtime counter. Only proofs use j;
the fixed cyclic program reads the live finite mode and digits. -/
theorem texFrameSlotsActualAdvanceRuntimePrefixWithNewGuide {a b raw old : Nat}
    (K u m j : Nat) (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (lo hi : Fin raw → Bool) (oldA : Fin a → Fin old)
    (keepFirst : ∀ x l h, oldA (putFirst x l h)=oldA x)
    (keepLater : ∀ x l h, oldA (putLater x l h)=oldA x)
    (seed : Configuration 6 a b) (x : Configuration (texFrameSlotsModeCount K) a b)
    (prefixState : TexFrameSlotsRuntimePrefix K u m F oldA seed j x)
    (uPos : 0<u) (mPos : 0<m) (kPos : 0<K) (more : j+1<2^u)
    (B0 : Int) (aligned : seed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1))
    (ownsA ownsB navA scratchB : Int → Prop)
    (leaseA : ∀ i<(2^u)*(K*m), ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (B0+Int.ofNat i))
    (arithLease : ∀ i<u, ownsB (seed.headB+Int.ofNat i) ∧ scratchB (seed.headB+Int.ofNat i))
    (shortRuler : ∀ i<m, let w := F.oldWord (seed.tapeB (B0+Int.ofNat i))
      lo w=decide (i=0) ∧ hi w=decide (i+1=m)) :
    let T := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let y := run T x (texFrameSlotsRuntimeMoreTicks K u m)
    TexFrameSlotsRuntimePrefix K u m F oldA seed (j+1) y ∧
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
  have afterBound : (j+1)*D<(2^u)*D := Nat.mul_lt_mul_of_pos_right more dPos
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
    exact leaseA _ ((indexBeforeNext i inside).trans afterBound)
  have nextGrant (_ : j+1<2^u) : ownsA (digitSeed.headA+Int.ofNat D) := by
    rw [address,← jEnd]
    exact (leaseA _ afterBound).1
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
  have notLast : ¬j+1=2^u := Nat.ne_of_lt more
  have flag : decide (j+1=2^u)=false := decide_eq_false notLast
  dsimp only at paid
  rw [flag,localExact] at paid
  simp only [Bool.false_eq_true,ite_false] at paid
  obtain ⟨mode,headA,headB,paintNow,projectA,outsideA,projectB,outsideB,digits,value⟩ := paid
  have moreGen : texFrameSlotsRuntimeGeneration (j+1)=1 := ite_eq_right (Nat.succ_ne_zero j)
  refine ⟨?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [moreGen]
      exact mode
    · have p : y.headA=digitSeed.headA+Int.ofNat D := headA
      rw [p,address,← jEnd]
    · exact headB.trans prefixState.headB
    · intro z
      exact (projectA z).trans (prefixState.projectA z)
    · intro z outside
      have oldOut : z<seed.headA ∨ seed.headA+Int.ofNat (j*D)≤z := by
        rcases outside with left | right
        · exact Or.inl left
        · exact Or.inr (intStartBeforeNext.trans right)
      have freshOut (i : Nat) (within : i<D) : z≠digitSeed.headA+Int.ofNat i := by
        rw [address]
        rcases outside with left | right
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
    · change texSlotCounterValue u (fun i => F.digit (y.tapeB (x.headB+Int.ofNat i)))=j+1 at value
      rwa [prefixState.headB] at value
  · intro i within
    let z := seed.headA+Int.ofNat (j*D+i)
    have initial : x.tapeA z=seed.tapeA z := prefixState.outsideA z (Or.inr (intAtStart i))
    have physical := paintNow i within
    change y.tapeA (digitSeed.headA+Int.ofNat i)=
      (if (texFrameSlotsVariant g false).val/2=0 then putFirst else putLater)
        (digitSeed.tapeA (digitSeed.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=D)) at physical
    have divider : (texFrameSlotsVariant g false).val/2=g.val := by
      change (2*g.val)/2=g.val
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

theorem texFrameSlotsActualAdvanceRuntimePrefix {a b raw old : Nat}
    (K u m j : Nat) (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (lo hi : Fin raw → Bool) (oldA : Fin a → Fin old)
    (keepFirst : ∀ x l h, oldA (putFirst x l h)=oldA x)
    (keepLater : ∀ x l h, oldA (putLater x l h)=oldA x)
    (seed : Configuration 6 a b) (x : Configuration (texFrameSlotsModeCount K) a b)
    (prefixState : TexFrameSlotsRuntimePrefix K u m F oldA seed j x)
    (uPos : 0<u) (mPos : 0<m) (kPos : 0<K) (more : j+1<2^u)
    (B0 : Int) (aligned : seed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1))
    (ownsA ownsB navA scratchB : Int → Prop)
    (leaseA : ∀ i<(2^u)*(K*m), ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (B0+Int.ofNat i))
    (arithLease : ∀ i<u, ownsB (seed.headB+Int.ofNat i) ∧ scratchB (seed.headB+Int.ofNat i))
    (shortRuler : ∀ i<m, let w := F.oldWord (seed.tapeB (B0+Int.ofNat i))
      lo w=decide (i=0) ∧ hi w=decide (i+1=m)) :
    let T := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    TexFrameSlotsRuntimePrefix K u m F oldA seed (j+1)
      (run T x (texFrameSlotsRuntimeMoreTicks K u m)) := by
  intro T
  exact (texFrameSlotsActualAdvanceRuntimePrefixWithNewGuide K u m j F putFirst putLater lo hi oldA
    keepFirst keepLater seed x prefixState uPos mPos kPos more B0 aligned ownsA ownsB navA scratchB
    leaseA leaseB arithLease shortRuler).1

/-- All actual pre-last slot boundaries from one original initialized
counter seed on one fixed compiled table. The true overflow and final
B home are deliberately separate next endpoints. -/
theorem texFrameSlotsActualEveryRuntimePrefix {a b raw old : Nat}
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
    ∀ j<2^u, TexFrameSlotsRuntimePrefix K u m F oldA seed j
      (R (j*texFrameSlotsRuntimeMoreTicks K u m)) := by
  intro T R j within
  induction j with
  | zero =>
    rw [Nat.zero_mul]
    change TexFrameSlotsRuntimePrefix K u m F oldA seed 0 (texFrameSlotsCounterCfg K 0 seed)
    refine ⟨?_,?_,rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,arithMarks,counterZero⟩
    · change texFrameSlotsCounterMode K 0 seed.state=texFrameSlotsCounterMode K 0 0
      rw [counterStart]
    · change seed.headA=seed.headA+Int.ofNat (0*(K*m))
      have zeroOffset : Int.ofNat (0*(K*m))=(0 : Int) :=
        (congrArg Int.ofNat (Nat.zero_mul (K*m))).trans rfl
      exact ((congrArg (fun d : Int => seed.headA+d) zeroOffset).trans (Int.add_zero _)).symm
  | succ j ih =>
    let d := texFrameSlotsRuntimeMoreTicks K u m
    let x := R (j*d)
    have before : j<2^u := by omega
    have past : TexFrameSlotsRuntimePrefix K u m F oldA seed j x := ih before
    have advanced := texFrameSlotsActualAdvanceRuntimePrefix K u m j F putFirst putLater lo hi oldA
      keepFirst keepLater seed x past uPos mPos kPos within B0 aligned ownsA ownsB navA scratchB
      leaseA leaseB arithLease shortRuler
    have clock : R ((j+1)*d)=run T x d := by
      rw [Nat.succ_mul]
      exact texFrameSlotsRuntimeAppend T (texFrameSlotsCounterCfg K 0 seed) (j*d) d
    change TexFrameSlotsRuntimePrefix K u m F oldA seed (j+1) (R ((j+1)*d))
    rw [clock]
    exact advanced

end TwoTapes.Physical.Preparation
