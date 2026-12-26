module

public import WindowUnaryBHeaderExit
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- At a real first cut of the installed caller, execute the exact
original B-header scanner. Only its genuine last-bit observations
are used. The original seed and every pre-cut configuration are
kept, there is no handoff tick, and both tapes are unchanged. -/
theorem texModernOriginalHeaderExitGraftPaid {q a b : Nat}
    (old : Table q a b) (src : Configuration q a b) (k : Nat) (gate : Fin q)
    (s : Nat) (positive : 0<s) (lastB : Fin b → Bool)
    (hit : (run old src k).state=gate)
    (past : ∀ t<k, (run old src t).state≠gate)
    (header : ∀ i<s, lastB ((run old src k).tapeB ((run old src k).headB+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB : Int → Prop) (aGrant : ownsA (run old src k).headA)
    (bGrant : ∀ i≤s, ownsB ((run old src k).headB+Int.ofNat i)) :
    let x := run old src k
    let exit := unaryBHeaderExitTable (a := a) lastB
    let R := run (phaseSpliceTable old exit gate (0 : Fin 2)) (phaseSpliceOldCfg 2 src)
    let out := R (k+s)
    (∀ t≤k, R t=phaseSpliceOldCfg 2 (run old src t)) ∧
    (∀ t<k+s, (R t).state≠phaseSpliceNewMode q (1 : Fin 2)) ∧
    out.state=phaseSpliceNewMode q (1 : Fin 2) ∧ out.headA=x.headA ∧ out.headB=x.headB+Int.ofNat s ∧
    out.tapeA=x.tapeA ∧ out.tapeB=x.tapeB ∧
    (∀ i≤s, ownsA (R (k+i)).headA ∧ ownsB (R (k+i)).headB) := by
  intro x exit R out
  let c := phaseSpliceView (0 : Fin 2) x
  obtain ⟨frames,early,done⟩ := unaryBHeaderExitMeasured lastB c s positive rfl header ownsA ownsB aGrant bGrant
  obtain ⟨same,after⟩ := runPhaseSpliceAtFirst old exit gate (0 : Fin 2) src k hit past
  have sameR (t : Nat) (ht : t≤k) : R t=phaseSpliceOldCfg 2 (run old src t) := same t ht
  have paid (i : Nat) (pos : 0<i) : R (k+i)=phaseSpliceNewCfg q (run exit c i) := by
    have row := after (i-1)
    rw [show i-1+1=i by omega] at row
    exact row
  have last := paid s positive
  obtain ⟨_,headA,headB,tapeA,tapeB,_,_⟩ := frames s (Nat.le_refl _)
  refine ⟨sameR,?_,(congrArg Configuration.state last).trans (congrArg (phaseSpliceNewMode q) done),
    (congrArg Configuration.headA last).trans headA,(congrArg Configuration.headB last).trans headB,
    (congrArg Configuration.tapeA last).trans tapeA,(congrArg Configuration.tapeB last).trans tapeB,?_⟩
  · intro t ht bad
    by_cases before : t≤k
    · have lifted : (phaseSpliceOldCfg 2 (run old src t)).state=phaseSpliceNewMode q (1 : Fin 2) :=
        (congrArg Configuration.state (sameR t before)).symm.trans bad
      have value := congrArg (fun z : Fin (q+2) => z.val) lifted
      change (run old src t).state.val=q+1 at value
      have bounded := (run old src t).state.isLt
      omega
    · let i := t-k
      have pos : 0<i := by dsimp only [i]; omega
      have strict : i<s := by dsimp only [i]; omega
      have time : t=k+i := by dsimp only [i]; omega
      rw [time,paid i pos] at bad
      have value := congrArg (fun z : Fin (q+2) => z.val) bad
      change q+(run exit c i).state.val=q+1 at value
      have zero := early i strict
      change (run exit c i).state=0 at zero
      rw [zero] at value
      omega
  · intro i hi
    by_cases zero : i=0
    · subst i
      have atZero : R (k+0)=phaseSpliceOldCfg 2 (run old src k) := sameR k (Nat.le_refl _)
      rw [atZero]
      have startB := bGrant 0 (Nat.zero_le _)
      change ownsB (x.headB+0) at startB
      rw [Int.add_zero] at startB
      exact ⟨aGrant,startB⟩
    · rw [paid i (Nat.pos_of_ne_zero zero)]
      exact (frames i hi).2.2.2.2.2

end TwoTapes.Physical.Preparation
