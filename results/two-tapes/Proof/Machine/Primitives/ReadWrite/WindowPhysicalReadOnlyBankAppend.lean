module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A measured read-only physical bank: first terminal tick, exact
returned physical configuration with both tapes unchanged, and every
paid prefix confined to the actual two-head ownership predicates. -/
abbrev ReadOnlyBankRun {n a b : Nat} (T : Table n a b)
    (c : Configuration n a b) (paid : Nat) (stop : Fin n)
    (endA endB : Int) (ownsA ownsB : Int → Prop) : Prop :=
  (∀ t < paid, (run T c t).state ≠ stop) ∧
  run T c paid = ⟨stop,c.tapeA,c.tapeB,endA,endB⟩ ∧
  (∀ t ≤ paid, ownsA (run T c t).headA ∧ ownsB (run T c t).headB)

/-- Join two already measured physical read-only banks at the actual
first handoff. The new phase executes its own first paid row at the
next tick, and no extra transition is charged. -/
theorem readOnlyBankAppend {n m a b : Nat}
    (old : Table n a b) (next : Table m a b)
    (c : Configuration n a b) (p q : Nat)
    (handoff : Fin n) (launch stop : Fin m)
    (midA midB endA endB : Int) (ownsA ownsB : Int → Prop)
    (first : ReadOnlyBankRun old c p handoff midA midB ownsA ownsB)
    (second : ReadOnlyBankRun next
      ⟨launch,c.tapeA,c.tapeB,midA,midB⟩ q stop endA endB ownsA ownsB)
    (positive : 0 < q) :
    ReadOnlyBankRun (phaseSpliceTable old next handoff launch)
      (phaseSpliceOldCfg m c) (p+q) (phaseSpliceNewMode n stop)
      endA endB ownsA ownsB := by
  let seed : Configuration m a b := ⟨launch,c.tapeA,c.tapeB,midA,midB⟩
  have hit : (run old c p).state=handoff :=
    congrArg (fun v : Configuration n a b => v.state) first.2.1
  have actualSeed : phaseSpliceView launch (run old c p)=seed :=
    congrArg (phaseSpliceView launch) first.2.1
  have joined := runPhaseSpliceAtFirst old next handoff launch c p hit first.1
  let R := run (phaseSpliceTable old next handoff launch) (phaseSpliceOldCfg m c)
  have before (t : Nat) (ht : t≤p) :
      R t=phaseSpliceOldCfg m (run old c t) := joined.1 t ht
  have after (j : Nat) (hj : 0<j) :
      R (p+j)=phaseSpliceNewCfg n (run next seed j) := by
    have exactRow := joined.2 (j-1)
    rw [show j-1+1=j by omega,actualSeed] at exactRow
    exact exactRow
  change (∀ t<p+q,(R t).state≠phaseSpliceNewMode n stop) ∧
    R (p+q)=⟨phaseSpliceNewMode n stop,c.tapeA,c.tapeB,endA,endB⟩ ∧
    (∀ t≤p+q,ownsA (R t).headA ∧ ownsB (R t).headB)
  refine ⟨?_,?_,?_⟩
  · intro t ht
    by_cases pre : t≤p
    · rw [before t pre]
      intro bad
      have eq := congrArg Fin.val bad
      change (run old c t).state.val=n+stop.val at eq
      have bound := (run old c t).state.isLt
      omega
    · have split : p+(t-p)=t := by omega
      have pos : 0<t-p := by omega
      rw [←split,after _ pos]
      intro bad
      have eq := congrArg Fin.val bad
      change n+(run next seed (t-p)).state.val=n+stop.val at eq
      exact second.1 (t-p) (by omega) (Fin.ext (Nat.add_left_cancel eq))
  · rw [after q positive]
    exact congrArg (phaseSpliceNewCfg n) second.2.1
  · intro t ht
    by_cases pre : t≤p
    · rw [before t pre]
      exact first.2.2 t pre
    · have split : p+(t-p)=t := by omega
      have pos : 0<t-p := by omega
      rw [←split,after _ pos]
      exact second.2.2 (t-p) (by omega)

end TwoTapes.Physical.Preparation
