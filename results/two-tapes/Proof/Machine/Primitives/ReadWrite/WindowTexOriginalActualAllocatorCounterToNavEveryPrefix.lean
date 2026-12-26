module
public import WindowTexFixedBFrameSlotsCounterToMountedNav
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texFrameCyclicPrefixRunAppend {q a b : Nat} (T : Table q a b)
    (c : Configuration q a b) (base extra : Nat) :
    run T c (base+extra)=run T (run T c base) extra := by
  induction extra with
  | zero => rfl
  | succ extra ih => exact congrArg (step T) ih

private theorem texFrameCyclicPrefixEcho {b : Nat} (t : Int → Fin b) (i : Int) :
    overwrite t i (t i)=t := by
  funext j
  by_cases equal : j=i
  · subst j
    simp [overwrite]
  · simp [overwrite,equal]

/-- A real runtime counter, not a finite mode indexed by the arity, selects
the next whole-slot navigation. The arithmetic run and actual short ruler share a measured physical
high endpoint. They have independent ownership leases, and the arithmetic
bank may extend to the left for the small four-unit-child call. -/
theorem texOriginalActualAllocatorCounterToNavEveryPrefix {a b raw : Nat} (K : Nat) (g : Fin 2)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (c : Configuration 6 a b)
    (u j m : Nat) (uPos : 0<u) (start : c.state=0)
    (shortOrigin : Int)
    (aligned : c.headB+Int.ofNat (u-1)=shortOrigin+Int.ofNat (m-1))
    (index : texSlotCounterValue u (fun i => F.digit (c.tapeB (c.headB+Int.ofNat i)))=j)
    (ownsA ownsB scratchB : Int → Prop) (parked : ownsA c.headA)
    (lease : ∀ i<u, ownsB (c.headB+Int.ofNat i) ∧ scratchB (c.headB+Int.ofNat i))
    (marks : ∀ i<u, let y := c.tapeB (c.headB+Int.ofNat i)
      F.lo y=decide (i=0) ∧ F.hi y=decide (i+1=u)) :
    let cyclic := texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh
    let R := run cyclic (texFrameSlotsCounterCfg K g c)
    let overflow : Bool := decide (j+1=2^u)
    let y := R (2*u+1+u)
    y.state=texFrameSlotsNavMode K (texFrameSlotsVariant g overflow) 0 ∧
    y.headA=c.headA ∧ y.headB=texSlotKNavAnchor shortOrigin m 0 ∧ y.tapeA=c.tapeA ∧
    (∀ z, F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z, (∀ i<u, z≠c.headB+Int.ofNat i) → y.tapeB z=c.tapeB z) ∧
    (∀ i<u, let w := y.tapeB (c.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i => F.digit (y.tapeB (c.headB+Int.ofNat i)))=
      (if overflow then 0 else j+1) ∧
    (∀t≤2*u+1+u,(R t).tapeA=c.tapeA∧
      (∀z,F.oldWord ((R t).tapeB z)=F.oldWord (c.tapeB z))∧
      (∀z,(∀i<u,z≠c.headB+Int.ofNat i)→(R t).tapeB z=c.tapeB z)∧
      ownsA (R t).headA∧ownsB (R t).headB) := by
  intro cyclic R overflow y
  let x := R (2*u)
  let d := R (2*u+1)
  have cyclicCount := texFrameSlotsCyclicMeasuredCounter K g F putFirst putLater shortLow shortHigh
    c u j uPos start index ownsA ownsB scratchB parked lease marks
  have same : x=texFrameSlotsCounterCfg K g (run (texSlotCounterAdvanceTable F) c (2*u)) :=
    cyclicCount.1 (2*u) (Nat.le_refl _)
  have localPaid := texSlotCounterAdvanceMeasured F c u uPos start ownsA ownsB scratchB parked lease marks
  obtain ⟨_,_,_,_,_,visit,_,oldWords,outside,delimit,_⟩ := localPaid
  have branch : x.state=texFrameSlotsCounterMode K g (if overflow then 5 else 4) ∧
      texSlotCounterValue u (fun i => F.digit (x.tapeB (c.headB+Int.ofNat i)))=
        (if overflow then 0 else j+1) := by
    by_cases last : j+1=2^u
    · have flag : overflow=true := decide_eq_true last
      rw [flag]
      exact cyclicCount.2.2.2.2 last
    · have flag : overflow=false := decide_eq_false last
      rw [flag]
      exact cyclicCount.2.2.2.1 (by
        have below := cyclicCount.2.1
        omega)
  have headA : x.headA=c.headA := by
    rw [same]
    exact (visit (2*u) (Nat.le_refl _)).1
  have tapeA : x.tapeA=c.tapeA := by
    rw [same]
    exact (visit (2*u) (Nat.le_refl _)).2.1
  have headB : x.headB=c.headB := cyclicCount.2.2.1
  have choose : cyclic x.state (x.tapeA x.headA) (x.tapeB x.headB)=
      ⟨texFrameSlotsHighMode K (texFrameSlotsVariant g overflow),
        x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ := by
    rw [branch.1]
    exact texFrameSlotsCounterTerminalRoute K F putFirst putLater shortLow shortHigh
      g overflow (x.tapeA x.headA) (x.tapeB x.headB)
  have route : d=⟨texFrameSlotsHighMode K (texFrameSlotsVariant g overflow),
      x.tapeA,x.tapeB,x.headA,x.headB⟩ := by
    change step cyclic x=_
    unfold step
    dsimp only
    rw [choose]
    change (⟨texFrameSlotsHighMode K (texFrameSlotsVariant g overflow),
      overwrite x.tapeA x.headA (x.tapeA x.headA),overwrite x.tapeB x.headB (x.tapeB x.headB),
      x.headA+0,x.headB+0⟩ : Configuration (texFrameSlotsModeCount K) a b)=_
    rw [texFrameCyclicPrefixEcho,texFrameCyclicPrefixEcho,Int.add_zero,Int.add_zero]
  have dMode : d.state=texFrameSlotsHighMode K (texFrameSlotsVariant g overflow) :=
    congrArg (fun s : Configuration (texFrameSlotsModeCount K) a b => s.state) route
  have dHeadA : d.headA=x.headA := by
    have projected := congrArg (fun s : Configuration (texFrameSlotsModeCount K) a b => s.headA) route
    exact projected
  have dHeadB : d.headB=x.headB := by
    have projected := congrArg (fun s : Configuration (texFrameSlotsModeCount K) a b => s.headB) route
    exact projected
  have dTapeA : d.tapeA=x.tapeA := by
    have projected := congrArg (fun s : Configuration (texFrameSlotsModeCount K) a b => s.tapeA) route
    exact projected
  have dTapeB : d.tapeB=x.tapeB := by
    have projected := congrArg (fun s : Configuration (texFrameSlotsModeCount K) a b => s.tapeB) route
    exact projected
  have stillMarked (i : Nat) (hi : i<u) :
      F.lo (x.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      F.hi (x.tapeB (c.headB+Int.ofNat i))=decide (i+1=u) := by
    rw [same]
    exact (delimit i hi).2
  have highGuide (i : Nat) (hi : i<u) :
      F.hi (d.tapeB (c.headB+Int.ofNat i))=decide (i+1=u) := by
    rw [dTapeB]
    exact (stillMarked i hi).2
  have stage := texFrameSlotsMeasuredArithmeticHigh K (texFrameSlotsVariant g overflow)
    F putFirst putLater shortLow shortHigh c.headB u uPos d dMode (dHeadB.trans headB)
    highGuide ownsA ownsB ((dHeadA.trans headA).symm ▸ parked) (fun i hi => (lease i hi).1)
  have alignedHigh : c.headB+Int.ofNat (u-1)=texSlotKNavAnchor shortOrigin m 0 := aligned
  have actual : y=run cyclic d u :=
    texFrameCyclicPrefixRunAppend cyclic (texFrameSlotsCounterCfg K g c) (2*u+1) u
  obtain ⟨_,navMode,navHigh,chronology⟩ := stage
  obtain ⟨park,holdA,holdB,_,_⟩ := chronology u (Nat.le_refl _)
  have finalA : y.headA=c.headA := by
    rw [actual]
    exact park.trans (dHeadA.trans headA)
  have finalB : y.tapeB=x.tapeB := by
    rw [actual]
    exact holdB.trans dTapeB
  refine ⟨?_,finalA,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual]
    exact navMode
  · rw [actual]
    exact navHigh.trans alignedHigh
  · rw [actual]
    exact holdA.trans (dTapeA.trans tapeA)
  · intro z
    rw [finalB,same]
    exact oldWords (2*u) (Nat.le_refl _) z
  · intro z clear
    rw [finalB,same]
    exact outside (2*u) (Nat.le_refl _) z clear
  · intro i hi
    rw [finalB]
    exact stillMarked i hi
  · rw [finalB]
    exact branch.2
  · intro t ht
    by_cases early:t≤2*u
    · have eq : R t=texFrameSlotsCounterCfg K g (run (texSlotCounterAdvanceTable F) c t) := cyclicCount.1 t early
      rw [eq]
      obtain ⟨_,a,va,vb⟩:=visit t early
      exact ⟨a,oldWords t early,outside t early,va,vb⟩
    · let i:=t-(2*u+1)
      have clock:2*u+1+i=t:=by dsimp [i];omega
      have within:i≤u:=by dsimp [i];omega
      have joined:R t=run cyclic d i:=by
        rw [←clock]
        exact texFrameCyclicPrefixRunAppend cyclic (texFrameSlotsCounterCfg K g c) (2*u+1) i
      rw [joined]
      obtain ⟨_,a,b,va,vb⟩:=chronology i within
      refine ⟨a.trans (dTapeA.trans tapeA),?_,?_,va,vb⟩
      · intro z
        rw [b,dTapeB,same]
        exact oldWords (2*u) (Nat.le_refl _) z
      · intro z hz
        rw [b,dTapeB,same]
        exact outside (2*u) (Nat.le_refl _) z hz

end TwoTapes.Physical.Preparation
