module
public import WindowUnaryLiteralPackedShortCycleFromQ50
import all WindowUnaryLiteralPackedShortCycleFromQ50
public import WindowUnaryLiteralScaleCycle
import Mathlib.Data.Nat.Find

public section
namespace TwoTapes.Physical.Preparation

/-- Continue actual q50 on the original installed T5 rows. Both
configurations use the same physical alphabet, with no field lift. -/
theorem literalShortCycleFromQ50SameAlphabet {a b : Nat}
    (old : Table 29 a b) (author : Table 21 a b)
    (bank : Table 52 a b) (initial : Configuration 102 a b)
    (first : Nat)
    (hit : (run (unaryBReturnShortTable old
      (literalShortCopyInstall author (literalShortCycleSuffix bank))) initial first).state=50) :
    let suffix := literalShortCopyInstall author (literalShortCycleSuffix bank)
    let T := unaryBReturnShortTable old suffix
    let R := run T initial
    let x := R first
    let seed : Configuration 52 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
    ∀ t : Nat, R (first+t)=
      unaryBReturnShortNewCfg (literalShortCycleEmbed (run bank seed t)) := by
  intro suffix T R x seed t
  have entered : x=unaryBReturnShortNewCfg (literalShortCycleEmbed seed) := by
    have mode : x.state=50 := hit
    exact congrArg (fun q : Fin 102 =>
      (⟨q,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 102 a b)) mode
  have append (j : Nat) : R (first+j)=run T x j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (R (first+j))=step T (run T x j)
      rw [ih]
  rw [append,entered,unaryBReturnShortDelegate]
  exact congrArg unaryBReturnShortNewCfg (literalShortCycleInstalledRun author bank seed t)


/-- In the actual installed, same-alphabet T5 scale, terminal q100
is stationary on both complete tape words. -/
theorem literalSameAlphabetScaleQ100Holds {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p:=k) U) (old : Table 29 a b) (author : Table 21 a b)
    (c : Configuration 102 a b) (hit : c.state=100) :
    step (unaryBReturnShortTable old
      (literalShortCopyInstall author (literalShortCycleSuffix (literalScaleCycleTable S)))) c=c := by
  let T := unaryBReturnShortTable old
      (literalShortCopyInstall author (literalShortCycleSuffix (literalScaleCycleTable S)))
  let x := c.tapeA c.headA
  let y := c.tapeB c.headB
  have raw : T 100 x y=⟨100,x,y,.stay,.stay⟩ := rfl
  have row : T c.state x y=⟨100,x,y,.stay,.stay⟩ := by rw [hit,raw]
  have hold {n : Nat} (w : Int → Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext p
    by_cases eq : p=z <;> simp [overwrite,eq]
  unfold step
  dsimp only
  change (let e := T c.state x y; (⟨e.state,overwrite c.tapeA c.headA e.writeA,
    overwrite c.tapeB c.headB e.writeB,c.headA+e.moveA.delta,c.headB+e.moveB.delta⟩ :
    Configuration 102 a b))=c
  rw [row]
  change (⟨100,overwrite c.tapeA c.headA (c.tapeA c.headA),
    overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+Motion.stay.delta,c.headB+Motion.stay.delta⟩ :
    Configuration 102 a b)=c
  rw [hold,hold]
  simp only [Motion.delta,Int.add_zero,← hit]

theorem literalSameAlphabetScaleFirstQ100 {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p:=k) U) (old : Table 29 a b) (author : Table 21 a b)
    (c : Configuration 102 a b) (time : Nat)
    (hit : (run (unaryBReturnShortTable old
        (literalShortCopyInstall author (literalShortCycleSuffix (literalScaleCycleTable S))))
      c time).state=100) :
    let T := unaryBReturnShortTable old
      (literalShortCopyInstall author (literalShortCycleSuffix (literalScaleCycleTable S)))
    let R := run T c
    ∃ first≤time, (∀ t<first, (R t).state≠100) ∧ (R first).state=100 ∧ R first=R time := by
  intro T R
  classical
  let predicate (t : Nat) := (R t).state=100
  have existence : ∃ t, predicate t := ⟨time,hit⟩
  let first := Nat.find existence
  have reached : predicate first := Nat.find_spec existence
  have bound : first≤time := Nat.find_min' existence hit
  have absent (t : Nat) (small : t<first) : ¬predicate t :=
    Nat.find_min existence small
  have stay (j : Nat) : R (first+j)=R first := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (R (first+j))=R first
      rw [ih]
      exact literalSameAlphabetScaleQ100Holds S old author (R first) reached
  have clock : first+(time-first)=time := by omega
  have fixed := stay (time-first)
  rw [clock] at fixed
  exact ⟨first,bound,absent,reached,fixed.symm⟩

end TwoTapes.Physical.Preparation
