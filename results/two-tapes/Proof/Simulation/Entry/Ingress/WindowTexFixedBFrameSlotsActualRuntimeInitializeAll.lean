module
public import WindowTexFixedBFrameSlotsActualLastRuntimeSlot
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texFrameSlotsLiteralAllocatorAppend {q a b : Nat} (T : Table q a b)
    (seed : Configuration q a b) (first later : Nat) :
    run T seed (first+later)=run T (run T seed first) later := by
  induction later with
  | zero => rfl
  | succ later ih => exact congrArg (step T) ih

/-- From a physically initialized arithmetic-local counter and short
ruler with independent leases, one fixed K-mode allocator pays all
2^u actual slots on its own clock through genuine overflow. It leaves
the last owned A cell, not the first slot's left entrance. The original
frame-wide A1/Bp homeward author and reanchor are separate. -/
theorem texFrameSlotsActualInitializeRuntimeAllSlots {a b raw old : Nat}
    (K u m : Nat) (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (lo hi : Fin raw → Bool) (oldA : Fin a → Fin old)
    (keepFirst : ∀ x l h, oldA (putFirst x l h)=oldA x)
    (keepLater : ∀ x l h, oldA (putLater x l h)=oldA x)
    (seed : Configuration 6 a b) (counterStart : seed.state=0)
    (counterZero : texSlotCounterValue u (fun i => F.digit (seed.tapeB (seed.headB+Int.ofNat i)))=0)
    (arithMarks : ∀ i<u, let w := seed.tapeB (seed.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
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
    let y := R ((2^u-1)*texFrameSlotsRuntimeMoreTicks K u m+texFrameSlotsRuntimeLastTicks K u m)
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
  intro T R y
  let b0 := (2:Nat)^u
  let j := b0-1
  let d := texFrameSlotsRuntimeMoreTicks K u m
  let x := R (j*d)
  have bPos : 0<b0 := Nat.pow_pos (by decide)
  have strictly : j<b0 := Nat.sub_lt bPos (by decide)
  have final : j+1=b0 := Nat.sub_add_cancel (Nat.succ_le_of_lt bPos)
  have proper := texFrameSlotsActualEveryRuntimePrefix K u m F putFirst putLater lo hi oldA
    keepFirst keepLater seed counterStart counterZero arithMarks uPos mPos kPos
    B0 aligned ownsA ownsB navA scratchB leaseA leaseB arithLease shortRuler j strictly
  have finish := texFrameSlotsActualRunLastSlotFromPrefix K u m j F putFirst putLater lo hi oldA
    keepFirst keepLater seed x proper uPos mPos kPos final B0 aligned
    ownsA ownsB navA scratchB leaseA leaseB arithLease shortRuler
  have actual : y=run T x (texFrameSlotsRuntimeLastTicks K u m) :=
    texFrameSlotsLiteralAllocatorAppend T (texFrameSlotsCounterCfg K 0 seed)
      (j*d) (texFrameSlotsRuntimeLastTicks K u m)
  rw [actual]
  exact finish

end TwoTapes.Physical.Preparation
