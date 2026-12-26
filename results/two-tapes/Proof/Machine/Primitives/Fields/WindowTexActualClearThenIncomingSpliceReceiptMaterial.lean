module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Symbolic firstness and visits for the actual clear→mounted next splice.
The supplied pre/post equalities are the separate native splice law.
No new physical run or terminal is assumed in its concrete caller. -/
theorem texActualClearThenIncomingSpliceReceiptMaterial {q n a b : Nat}
    (R : Nat→Configuration (q+n) a b)
    (clearR : Nat→Configuration q a b)
    (nextR : Nat→Configuration n a b)
    (posStop negStop : Fin n) (clock paid : Nat) (positive : 0<paid)
    (ownsA ownsB : Int→Prop)
    (pre : ∀ t≤clock,R t=phaseSpliceOldCfg n (clearR t))
    (post : ∀ i,0<i→R (clock+i)=phaseSpliceNewCfg q (nextR i))
    (early : ∀ i<paid,(nextR i).state≠posStop ∧ (nextR i).state≠negStop)
    (clearVisits : ∀ t≤clock,ownsA (clearR t).headA ∧ ownsB (clearR t).headB)
    (nextVisits : ∀ t≤paid,ownsA (nextR t).headA ∧ ownsB (nextR t).headB) :
    (∀ t<clock+paid,(R t).state≠phaseSpliceNewMode q posStop ∧ (R t).state≠phaseSpliceNewMode q negStop) ∧
    R (clock+paid)=phaseSpliceNewCfg q (nextR paid) ∧
    (∀ t≤clock+paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  have after (t : Nat) (later : clock<t) : R t=phaseSpliceNewCfg q (nextR (t-clock)) := by
    have time : t=clock+(t-clock) := by omega
    exact (congrArg R time).trans (post (t-clock) (by omega))
  refine ⟨?_,post paid positive,?_⟩
  · intro t ht
    by_cases before : t≤clock
    · rw [pre t before]
      have lim := (clearR t).state.isLt
      constructor
      · intro eq
        have val := congrArg Fin.val eq
        change (clearR t).state.val=q+posStop.val at val
        omega
      · intro eq
        have val := congrArg Fin.val eq
        change (clearR t).state.val=q+negStop.val at val
        omega
    · rw [after t (by omega)]
      have h := early (t-clock) (by omega)
      constructor
      · intro eq
        apply h.1
        apply Fin.ext
        have val := congrArg Fin.val eq
        change q+(nextR (t-clock)).state.val=q+posStop.val at val
        omega
      · intro eq
        apply h.2
        apply Fin.ext
        have val := congrArg Fin.val eq
        change q+(nextR (t-clock)).state.val=q+negStop.val at val
        omega
  · intro t ht
    by_cases before : t≤clock
    · rw [pre t before]
      exact clearVisits t before
    · rw [after t (by omega)]
      exact nextVisits (t-clock) (by omega)

end TwoTapes.Physical.Preparation
