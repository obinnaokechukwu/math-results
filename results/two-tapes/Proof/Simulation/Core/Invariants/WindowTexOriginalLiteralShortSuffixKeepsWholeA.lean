module
public import WindowUnaryLiteralFinalQ100Chronology
public import WindowUnaryLiteralShortCopyInstall
public import WindowUnaryLiteralPackedShortCycleFromQ50
import all WindowUnaryLiteralPackedShortCycleFromQ50
public import WindowUnaryLiteralSaturatedTrim
public import WindowUnaryBReturnShortCore
public import WindowUnaryLiteralScaleCycle
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- On the actual original literal short-copy, repeated halving,
measured trim and saturated final suffix, every A row is an echo
and A remains parked. This applies to the original q29 onward
subset of the actual 116-state machine and preserves the entire
first measured ruler, not just one digit. -/
theorem texOriginalLiteralShortSuffixKeepsWholeA {a b pa pb p : Nat}
    {U : UnaryCountCodec a b pa pb} (S : LiteralShortCopyFields (p:=p) U)
    (old : Table 29 a b) (c : Configuration 116 a b) (entry : 29≤c.state.val) :
    let suffix := literalShortCopyInstall (literalShortCopyTable S)
      (literalShortCycleSuffix (literalScaleCycleTable S))
    let T5 := unaryBReturnShortTable old suffix
    let T := literalFinalQ100Table T5 (literalExtraTrimTable S)
    ∀ t,29≤(run T c t).state.val ∧ (run T c t).tapeA=c.tapeA ∧
      (run T c t).headA=c.headA := by
  intro suffix T5 T
  have author (q : Fin 21) (x : Fin a) (y : Fin b) :
      (literalShortCopyTable S q x y).writeA=x ∧ (literalShortCopyTable S q x y).moveA=.stay := by
    unfold literalShortCopyTable unaryCountTable
    split
    · dsimp only
      split
      · split <;> (repeat' first | exact ⟨rfl,rfl⟩ | split)
      · exact ⟨rfl,rfl⟩
    · split
      · exact ⟨rfl,rfl⟩
      · dsimp only
        split <;> exact ⟨rfl,rfl⟩
  have half (q : Fin 9) (x : Fin a) (y : Fin b) :
      (unaryHalfTable U q x y).writeA=x ∧ (unaryHalfTable U q x y).moveA=.stay := by
    unfold unaryHalfTable
    repeat' first | exact ⟨rfl,rfl⟩ | split | dsimp only
  have trim (q : Fin 5) (x : Fin a) (y : Fin b) :
      (literalMeasuredShortTrimTable S q x y).writeA=x ∧
        (literalMeasuredShortTrimTable S q x y).moveA=.stay := by
    unfold literalMeasuredShortTrimTable
    repeat' first | exact ⟨rfl,rfl⟩ | split
  have cycle (q : Fin 52) (x : Fin a) (y : Fin b) :
      (literalScaleCycleTable S q x y).writeA=x ∧ (literalScaleCycleTable S q x y).moveA=.stay := by
    unfold literalScaleCycleTable
    split
    · exact half _ x y
    · split
      · exact trim _ x y
      · exact ⟨rfl,rfl⟩
  have suff (q : Fin 73) (x : Fin a) (y : Fin b) :
      (suffix q x y).writeA=x ∧ (suffix q x y).moveA=.stay := by
    unfold suffix literalShortCopyInstall
    split
    · exact author _ x y
    · unfold literalShortCycleSuffix
      split
      · exact cycle _ x y
      · exact ⟨rfl,rfl⟩
  have tail (q : Fin 14) (x : Fin a) (y : Fin b) :
      (literalExtraTrimTable S q x y).writeA=x ∧ (literalExtraTrimTable S q x y).moveA=.stay := by
    unfold literalExtraTrimTable
    split
    · dsimp only
      split
      · exact ⟨rfl,rfl⟩
      · exact trim _ x y
    · exact ⟨rfl,rfl⟩
  have t5 (q : Fin 102) (x : Fin a) (y : Fin b) (hq : 29≤q.val) :
      29≤(T5 q x y).state.val ∧ (T5 q x y).writeA=x ∧ (T5 q x y).moveA=.stay := by
    have nep : q≠28 := by intro e; rw [e] at hq; omega
    have out : ¬q.val<29 := by omega
    unfold T5 unaryBReturnShortTable
    rw [ite_eq_right nep,dite_eq_right out]
    refine ⟨?_,(suff _ x y).1,(suff _ x y).2⟩
    change 29≤29+_
    omega
  have rows (q : Fin 116) (x : Fin a) (y : Fin b) (hq : 29≤q.val) :
      29≤(T q x y).state.val ∧ (T q x y).writeA=x ∧ (T q x y).moveA=.stay := by
    unfold T literalFinalQ100Table
    split
    · exact ⟨by change 29≤102; decide,rfl,rfl⟩
    · split
      · exact t5 _ x y hq
      · refine ⟨?_,(tail _ x y).1,(tail _ x y).2⟩
        change 29≤102+_
        omega
  have echo (v : Int→Fin a) (z : Int) : overwrite v z (v z)=v := by
    funext i
    by_cases hit : i=z <;> simp [overwrite,hit]
  intro t
  induction t with
  | zero => exact ⟨entry,rfl,rfl⟩
  | succ t ih =>
    let z := run T c t
    obtain ⟨mode,write,move⟩ := rows z.state (z.tapeA z.headA) (z.tapeB z.headB) ih.1
    refine ⟨mode,?_,?_⟩
    · change overwrite z.tapeA z.headA (T z.state (z.tapeA z.headA) (z.tapeB z.headB)).writeA=c.tapeA
      rw [write,echo]
      exact ih.2.1
    · change z.headA+(T z.state (z.tapeA z.headA) (z.tapeB z.headB)).moveA.delta=c.headA
      rw [move]
      exact (Int.add_zero z.headA).trans ih.2.2

end TwoTapes.Physical.Preparation
