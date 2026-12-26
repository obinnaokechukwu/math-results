module
public import WindowTexFixedBFrameSlotsActualRuntimeInitializeAll
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal full words of the prefix of physically completed slots.
They are the original incoming A words with precisely the measured
first/later slot guides, not tape contents assumed by chart validity. -/
def TexFrameSlotsActualPaintedGuides {q a b : Nat} (K m : Nat)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (seed : Configuration 6 a b) (j : Nat) (x : Configuration q a b) : Prop :=
  ∀ i<j, ∀ t<K*m, let z := seed.headA+Int.ofNat (i*(K*m)+t)
    x.tapeA z=(if i=0 then putFirst else putLater) (seed.tapeA z)
      (decide (t=0)) (decide (t+1=K*m))

private theorem texFrameSlotsActualExtendPaintedGuides {q a b : Nat}
    (K m j : Nat) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (seed : Configuration 6 a b) (x y : Configuration q a b)
    (past : TexFrameSlotsActualPaintedGuides K m putFirst putLater seed j x)
    (now : ∀ t<K*m, let z := seed.headA+Int.ofNat (j*(K*m)+t)
      y.tapeA z=(if j=0 then putFirst else putLater) (seed.tapeA z)
        (decide (t=0)) (decide (t+1=K*m)))
    (raw : ∀ z, (∀ t<K*m, z≠seed.headA+Int.ofNat (j*(K*m)+t)) →
      y.tapeA z=x.tapeA z) :
    TexFrameSlotsActualPaintedGuides K m putFirst putLater seed (j+1) y := by
  intro i seen t range
  by_cases last : i=j
  · subst i
    exact now t range
  · have older : i<j := by omega
    have apart : (i+1)*(K*m)≤j*(K*m) :=
      Nat.mul_le_mul_right (K*m) (Nat.succ_le_of_lt older)
    rw [Nat.succ_mul] at apart
    let z := seed.headA+Int.ofNat (i*(K*m)+t)
    have outside (k : Nat) (_bound : k<K*m) : z≠seed.headA+Int.ofNat (j*(K*m)+k) := by
      have before : i*(K*m)+t<j*(K*m) :=
        (Nat.add_lt_add_left range (i*(K*m))).trans_le apart
      have later : j*(K*m)≤j*(K*m)+k := Nat.le_add_right _ _
      have signed : Int.ofNat (i*(K*m)+t)<Int.ofNat (j*(K*m)+k) :=
        Int.ofNat_lt.mpr (before.trans_le later)
      exact (Int.add_lt_add_left signed seed.headA).ne
    exact (raw z outside).trans (past i older t range)

private theorem texFrameSlotsActualGuideAppend {q a b : Nat} (T : Table q a b)
    (seed : Configuration q a b) (first later : Nat) :
    run T seed (first+later)=run T (run T seed first) later := by
  induction later with
  | zero => rfl
  | succ later ih => exact congrArg (step T) ih

/-- Every painted previous guide persists through the literal nonlast
counter/seek/navigation ticks, even at the next chronological boundary. -/
theorem texFrameSlotsActualEveryRuntimePrefixGuide {a b raw old : Nat}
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
    ∀ j<2^u, TexFrameSlotsActualPaintedGuides K m putFirst putLater seed j
      (R (j*texFrameSlotsRuntimeMoreTicks K u m)) := by
  intro T R j inside
  induction j with
  | zero =>
    intro i impossible
    omega
  | succ j ih =>
    let d := texFrameSlotsRuntimeMoreTicks K u m
    let x := R (j*d)
    have valid : j<2^u := by omega
    have past : TexFrameSlotsActualPaintedGuides K m putFirst putLater seed j x := ih valid
    have boundary := texFrameSlotsActualEveryRuntimePrefix K u m F putFirst putLater lo hi oldA
      keepFirst keepLater seed counterStart counterZero arithMarks uPos mPos kPos
      B0 aligned ownsA ownsB navA scratchB leaseA leaseB arithLease shortRuler j valid
    obtain ⟨_, painted, fence⟩ :=
      texFrameSlotsActualAdvanceRuntimePrefixWithNewGuide K u m j F putFirst putLater lo hi oldA
        keepFirst keepLater seed x boundary uPos mPos kPos inside B0 aligned ownsA ownsB navA scratchB
        leaseA leaseB arithLease shortRuler
    have clock : R ((j+1)*d)=run T x d := by
      rw [Nat.succ_mul]
      exact texFrameSlotsActualGuideAppend T (texFrameSlotsCounterCfg K 0 seed) (j*d) d
    change TexFrameSlotsActualPaintedGuides K m putFirst putLater seed (j+1) (R ((j+1)*d))
    rw [clock]
    exact texFrameSlotsActualExtendPaintedGuides K m j putFirst putLater seed x _ past painted fence

/-- Exact last writer plus preservation of all earlier raw guides,
on the same original fixed allocator trace. The full guide assignment
is a computed output rather than an independently assumed guide chart. -/
theorem texFrameSlotsActualInitializeRuntimeAllSlotsWithGuides {a b raw old : Nat}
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
    TexFrameSlotsActualPaintedGuides K m putFirst putLater seed (2^u) y := by
  intro T R y
  let b0 := (2:Nat)^u
  let j := b0-1
  let d := texFrameSlotsRuntimeMoreTicks K u m
  let x := R (j*d)
  have bPos : 0<b0 := Nat.pow_pos (by decide)
  have valid : j<b0 := Nat.sub_lt bPos (by decide)
  have final : j+1=b0 := Nat.sub_add_cancel (Nat.succ_le_of_lt bPos)
  have past : TexFrameSlotsActualPaintedGuides K m putFirst putLater seed j x :=
    texFrameSlotsActualEveryRuntimePrefixGuide K u m F putFirst putLater lo hi oldA
      keepFirst keepLater seed counterStart counterZero arithMarks uPos mPos kPos
      B0 aligned ownsA ownsB navA scratchB leaseA leaseB arithLease shortRuler j valid
  have boundary := texFrameSlotsActualEveryRuntimePrefix K u m F putFirst putLater lo hi oldA
    keepFirst keepLater seed counterStart counterZero arithMarks uPos mPos kPos
    B0 aligned ownsA ownsB navA scratchB leaseA leaseB arithLease shortRuler j valid
  obtain ⟨_,_,_,_,_,_,_,_,_,painted,fence⟩ :=
    texFrameSlotsActualRunLastSlotFromPrefixWithNewGuide K u m j F putFirst putLater lo hi oldA
      keepFirst keepLater seed x boundary uPos mPos kPos final B0 aligned
      ownsA ownsB navA scratchB leaseA leaseB arithLease shortRuler
  have actual : y=run T x (texFrameSlotsRuntimeLastTicks K u m) :=
    texFrameSlotsActualGuideAppend T (texFrameSlotsCounterCfg K 0 seed)
      (j*d) (texFrameSlotsRuntimeLastTicks K u m)
  change TexFrameSlotsActualPaintedGuides K m putFirst putLater seed b0 y
  rw [← final,actual]
  exact texFrameSlotsActualExtendPaintedGuides K m j putFirst putLater seed x _ past painted fence

end TwoTapes.Physical.Preparation
