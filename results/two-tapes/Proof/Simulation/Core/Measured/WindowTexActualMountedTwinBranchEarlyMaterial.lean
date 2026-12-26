module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Two equal-width disjoint physical phase ranges. The measured
read prefix and actual selected branch suffix have neither mounted
terminal before the paid endpoint. This scalar law does not produce
a physical run: its pre/lift equalities are discharged by the
separate native sign-branch mounting theorem. -/
theorem texActualMountedTwinBranchEarlyMaterial {q n a b : Nat}
    (R : Nat→Configuration ((q+n)+n) a b)
    (readRun : Nat→Configuration q a b)
    (posRun negRun : Nat→Configuration n a b)
    (localStop : Fin n) (sign : Bool) (clock paid : Nat)
    (pre : ∀ t≤clock,R t=phaseSpliceOldCfg n (phaseSpliceOldCfg n (readRun t)))
    (lift : ∀ i≤paid,0<i→R (clock+i)=if sign then
      phaseSpliceNewCfg (q+n) (negRun i)
      else phaseSpliceOldCfg n (phaseSpliceNewCfg q (posRun i)))
    (posEarly : sign=false→∀ i<paid,(posRun i).state≠localStop)
    (negEarly : sign=true→∀ i<paid,(negRun i).state≠localStop) :
    ∀ t<clock+paid,
       (R t).state≠phaseSpliceOldMode n (phaseSpliceNewMode q localStop) ∧
       (R t).state≠phaseSpliceNewMode (q+n) localStop := by
  intro t ht
  by_cases before : t≤clock
  · rw [pre t before]
    have lim := (readRun t).state.isLt
    constructor
    · intro eq
      have v := congrArg Fin.val eq
      change (readRun t).state.val=q+localStop.val at v
      omega
    · intro eq
      have v := congrArg Fin.val eq
      change (readRun t).state.val=q+n+localStop.val at v
      omega
  · let i := t-clock
    have time : t=clock+i := by dsimp [i]; omega
    have ip : 0<i := by dsimp [i]; omega
    have il : i<paid := by dsimp [i]; omega
    rw [time,lift i il.le ip]
    cases sign with
    | false =>
      change (phaseSpliceOldCfg n (phaseSpliceNewCfg q (posRun i))).state≠phaseSpliceOldMode n (phaseSpliceNewMode q localStop) ∧
        (phaseSpliceOldCfg n (phaseSpliceNewCfg q (posRun i))).state≠phaseSpliceNewMode (q+n) localStop
      constructor
      · intro eq
        have v := congrArg Fin.val eq
        change q+(posRun i).state.val=q+localStop.val at v
        apply posEarly rfl i il
        apply Fin.ext
        omega
      · intro eq
        have v := congrArg Fin.val eq
        have lim := (posRun i).state.isLt
        change q+(posRun i).state.val=q+n+localStop.val at v
        omega
    | true =>
      change (phaseSpliceNewCfg (q+n) (negRun i)).state≠phaseSpliceOldMode n (phaseSpliceNewMode q localStop) ∧
        (phaseSpliceNewCfg (q+n) (negRun i)).state≠phaseSpliceNewMode (q+n) localStop
      constructor
      · intro eq
        have v := congrArg Fin.val eq
        have lim := localStop.isLt
        change q+n+(negRun i).state.val=q+localStop.val at v
        omega
      · intro eq
        have v := congrArg Fin.val eq
        change q+n+(negRun i).state.val=q+n+localStop.val at v
        apply negEarly rfl i il
        apply Fin.ext
        omega

end TwoTapes.Physical.Preparation
