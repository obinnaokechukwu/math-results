module
public import WindowUnaryLiteralFinalQ100Chronology
public import WindowUnaryLiteralTwoSaturatedTrims
import Mathlib.Data.Nat.Find

public section
namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact two possible physical done modes of the outgoing scale
table, both fully stationary on the old packed alphabet. -/
theorem literalSameAlphabetCorrectedExitHolds {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := k) U)
    (old : Table 102 a b) (c : Configuration 116 a b)
    (ready : c.state=114 ∨ c.state=115) :
    step (literalFinalQ100Table old (literalExtraTrimTable S)) c=c := by
  let T := literalFinalQ100Table old (literalExtraTrimTable S)
  let u := c.tapeA c.headA
  let v := c.tapeB c.headB
  have raw₁ : T 114 u v=⟨114,u,v,.stay,.stay⟩ :=
    rfl
  have raw₂ : T 115 u v=⟨115,u,v,.stay,.stay⟩ :=
    rfl
  have row : T c.state u v=⟨c.state,u,v,.stay,.stay⟩ := by
    rcases ready with h | h
    · rw [h,raw₁]
    · rw [h,raw₂]
  have hold {n : Nat} (w : Int → Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext p
    by_cases eq : p=z <;> simp [overwrite,eq]
  change step T c=c
  unfold step
  dsimp only
  change (let e := T c.state u v; (⟨e.state,overwrite c.tapeA c.headA e.writeA,
    overwrite c.tapeB c.headB e.writeB,c.headA+e.moveA.delta,c.headB+e.moveB.delta⟩ :
    Configuration 116 a b))=c
  rw [row]
  change (⟨c.state,overwrite c.tapeA c.headA (c.tapeA c.headA),
    overwrite c.tapeB c.headB (c.tapeB c.headB),
    c.headA+Motion.stay.delta,c.headB+Motion.stay.delta⟩ :
    Configuration 116 a b)=c
  rw [hold,hold]
  simp only [Motion.delta,Int.add_zero]

/-- Replace the no-earlier-exit assumption by a least actual
physical cut. Both done modes hold the *whole* later-observed
configuration, so corrected header/ruler authority transports. -/
theorem literalSameAlphabetCorrectedExitFirst {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := k) U)
    (old : Table 102 a b) (c : Configuration 116 a b) (time : Nat)
    (ready :
      let R := run (literalFinalQ100Table old (literalExtraTrimTable S)) c
      (R time).state=114 ∨ (R time).state=115) :
    let T := literalFinalQ100Table old (literalExtraTrimTable S)
    let R := run T c
    ∃ first≤time, (∀ t<first, (R t).state≠114 ∧ (R t).state≠115) ∧ R first=R time := by
  intro T R
  classical
  let p (t : Nat) := (R t).state=114 ∨ (R t).state=115
  have existsP : ∃ t, p t := ⟨time,ready⟩
  let first := Nat.find existsP
  have reached : p first := Nat.find_spec existsP
  have bound : first≤time := Nat.find_min' existsP ready
  have noEarlier (t : Nat) (small : t<first) : ¬p t := Nat.find_min existsP small
  have steady (j : Nat) : R (first+j)=R first := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (R (first+j))=R first
      rw [ih]
      exact literalSameAlphabetCorrectedExitHolds S old (R first) reached
  have clk : first+(time-first)=time := by omega
  have same := steady (time-first)
  rw [clk] at same
  exact ⟨first,bound,fun t small => ⟨fun h => noEarlier t small (Or.inl h),
    fun h => noEarlier t small (Or.inr h)⟩,same.symm⟩

end TwoTapes.Physical.Preparation
