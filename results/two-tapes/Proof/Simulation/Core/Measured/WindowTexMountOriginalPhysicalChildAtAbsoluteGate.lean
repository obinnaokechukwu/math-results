module

public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texMountPhysicalChildAbsoluteAppend {q a b : Nat} (T : Table q a b)
    (seed : Configuration q a b) (first rest : Nat) :
    run T seed (first+rest)=run T (run T seed first) rest := by
  induction rest with
  | zero => rfl
  | succ t ih => exact congrArg (step T) ih

/-- Apply the genuine first-graft theorem to an already reached absolute
gate of the installed controller. The child seed is the physical view of
this gate; there is no standalone reseed or additional entry movement. -/
theorem texMountOriginalPhysicalChildAtAbsoluteGate {n m a b : Nat}
    (old : Table n a b) (child : Table m a b) (gate : Fin n) (launch : Fin m)
    (seed : Configuration (n+m) a b) (cut : Nat) :
    let T := phaseSpliceTable old child gate launch
    let R := run T seed
    (R cut).state=phaseSpliceOldMode m gate →
    ∀ t, 0<t →
      R (cut+t)=phaseSpliceNewCfg n (run child (phaseSpliceView launch (R cut)) t) := by
  intro T R ready t positive
  let here := R cut
  let oldView := phaseSpliceView gate here
  have eq : here=phaseSpliceOldCfg m oldView := by
    change here=⟨phaseSpliceOldMode m gate,here.tapeA,here.tapeB,here.headA,here.headB⟩
    change here.state=phaseSpliceOldMode m gate at ready
    rw [← ready]
  have viewEq : phaseSpliceView launch (run old oldView 0)=phaseSpliceView launch here := rfl
  obtain ⟨_,after⟩ := runPhaseSpliceAtFirst old child gate launch oldView 0 rfl
    (fun j no => (Nat.not_lt_zero j no).elim)
  have append : R (cut+t)=run T here t := texMountPhysicalChildAbsoluteAppend T seed cut t
  have lhs : R (cut+t)=run T (phaseSpliceOldCfg m oldView) t := by rw [append,← eq]
  rw [lhs]
  have h := after (t-1)
  rw [Nat.zero_add,viewEq,show t-1+1=t by omega] at h
  exact h

end TwoTapes.Physical.Preparation
