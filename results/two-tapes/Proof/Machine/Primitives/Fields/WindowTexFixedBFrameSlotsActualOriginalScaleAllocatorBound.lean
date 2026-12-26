module
public import WindowTexFixedBFrameSlotsActualRuntimePaintedGuides
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The literal paper scale uses exactly K·2^s owned A cells. After its
physical counter initialization on an independently owned B chart,
the original fixed table pays all slots in linear time and actually
writes their protected guide fields. The two original frame home
authors still have their own physical clocks. -/
theorem texFrameSlotsActualOriginalScaleAllocatorBound {a b raw old : Nat}
    (K s : Nat) (positive : 0<s) (kPos : 0<K) (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (lo hi : Fin raw → Bool) (oldA : Fin a → Fin old)
    (keepFirst : ∀ x l h, oldA (putFirst x l h)=oldA x)
    (keepLater : ∀ x l h, oldA (putLater x l h)=oldA x)
    (seed : Configuration 6 a b) (counterStart : seed.state=0)
    (B0 : Int) (ownsA ownsB navA scratchB : Int → Prop) :
    let u := texShortScale s
    let m := (2:Nat)^texShortExponent s
    (texSlotCounterValue u (fun i => F.digit (seed.tapeB (seed.headB+Int.ofNat i)))=0) →
    (∀ i<u, let w := seed.tapeB (seed.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) →
    seed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1) →
    (∀ i<K*(2^s), ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i)) →
    (∀ i<m, ownsB (B0+Int.ofNat i)) →
    (∀ i<u, ownsB (seed.headB+Int.ofNat i) ∧ scratchB (seed.headB+Int.ofNat i)) →
    (∀ i<m, let w := F.oldWord (seed.tapeB (B0+Int.ofNat i))
      lo w=decide (i=0) ∧ hi w=decide (i+1=m)) →
    let T := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let paid := (2^u-1)*texFrameSlotsRuntimeMoreTicks K u m+texFrameSlotsRuntimeLastTicks K u m
    let endFrame := run T (texFrameSlotsCounterCfg K 0 seed) paid
    paid≤(K+11)*(2^s) ∧
    endFrame.state=texFrameSlotsPaidStop K ∧
    endFrame.headA=seed.headA+Int.ofNat (K*(2^s)-1) ∧
    endFrame.headB=texSlotKNavAnchor B0 m K ∧
    (∀ z, oldA (endFrame.tapeA z)=oldA (seed.tapeA z)) ∧
    (∀ z, z<seed.headA ∨ seed.headA+Int.ofNat (K*(2^s))≤z → endFrame.tapeA z=seed.tapeA z) ∧
    (∀ z, F.oldWord (endFrame.tapeB z)=F.oldWord (seed.tapeB z)) ∧
    (∀ z, (∀ i<u, z≠seed.headB+Int.ofNat i) → endFrame.tapeB z=seed.tapeB z) ∧
    TexFrameSlotsActualPaintedGuides K m putFirst putLater seed (2^u) endFrame := by
  intro u m counterZero marks aligned leaseFrameA leaseShortB leaseArithB ruler _T paid endFrame
  have uPos : 0<u := Nat.lt_min.mpr ⟨positive,by omega⟩
  have mPos : 0<m := Nat.two_pow_pos _
  obtain ⟨scale,arithCost⟩ := texLiteralAllocatorWidthTimesSlots s
  have width : (2^u)*(K*m)=K*(2^s) := by
    calc
      (2^u)*(K*m) = K*((2^u)*m) := by ac_rfl
      _ = K*(2^s) := congrArg (fun w : Nat => K*w) scale
  have paidBound : paid≤(K+11)*(2^s) :=
    (texFrameSlotsActualCountedRuntimeTicksBound K u m mPos arithCost).trans_eq
      (congrArg (fun w : Nat => (K+11)*w) scale)
  have chartA (i : Nat) (inside : i<(2^u)*(K*m)) :
      ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i) :=
    leaseFrameA i (width ▸ inside)
  obtain ⟨halt,headA,headB,projectA,rawA,projectB,rawB,_,_⟩ :=
    texFrameSlotsActualInitializeRuntimeAllSlots K u m F putFirst putLater lo hi oldA
      keepFirst keepLater seed counterStart counterZero marks uPos mPos kPos B0 aligned
      ownsA ownsB navA scratchB chartA leaseShortB leaseArithB ruler
  have painted :=
    texFrameSlotsActualInitializeRuntimeAllSlotsWithGuides K u m F putFirst putLater lo hi oldA
      keepFirst keepLater seed counterStart counterZero marks uPos mPos kPos B0 aligned
      ownsA ownsB navA scratchB chartA leaseShortB leaseArithB ruler
  refine ⟨paidBound,halt,?_,headB,projectA,?_,projectB,rawB,painted⟩
  · exact headA.trans (congrArg (fun w : Nat => seed.headA+Int.ofNat (w-1)) width)
  · intro z outside
    apply rawA z
    rwa [width]

end TwoTapes.Physical.Preparation
