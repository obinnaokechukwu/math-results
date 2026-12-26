module
public import WindowUnaryLiteralShortCopyInstall
public import WindowUnaryBReturnShortReplay
public import WindowUnaryBFieldProtectedLift

public section
namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def literalShortCycleOut (q : Fin 52) : Fin 73 :=
  ⟨21+q.val, by have h := q.isLt; omega⟩

def literalShortCycleEmbed {a b : Nat} (c : Configuration 52 a b) : Configuration 73 a b :=
  ⟨literalShortCycleOut c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- Use exactly the 52 remaining physical controller modes after the
literal short author. The lower rows of this argument are unreachable
through the installed author, so no alternate low-state behavior is used. -/
def literalShortCycleSuffix {a b : Nat} (bank : Table 52 a b) : Table 73 a b :=
  fun q x y =>
    if 21≤q.val then
      let row := bank (Fin.ofNat 52 (q.val-21)) x y
      ⟨literalShortCycleOut row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem literalShortCycleInstalledRun {a b : Nat} (author : Table 21 a b)
    (bank : Table 52 a b) (c : Configuration 52 a b) (t : Nat) :
    run (literalShortCopyInstall author (literalShortCycleSuffix bank)) (literalShortCycleEmbed c) t=
      literalShortCycleEmbed (run bank c t) := by
  have row (q : Fin 52) (x : Fin a) (y : Fin b) :
      let p := bank q x y
      literalShortCopyInstall author (literalShortCycleSuffix bank) (literalShortCycleOut q) x y=
        ⟨literalShortCycleOut p.state,p.writeA,p.writeB,p.moveA,p.moveB⟩ := by
    have outer : ¬(literalShortCycleOut q).val<21 := by
      change ¬(21+q.val<21)
      omega
    have inner : 21≤(literalShortCycleOut q).val := Nat.le_of_not_gt outer
    have eq : (literalShortCycleOut q).val-21=q.val := by
      change 21+q.val-21=q.val
      omega
    have box : Fin.ofNat 52 q.val=q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
    unfold literalShortCopyInstall literalShortCycleSuffix
    dsimp only
    rw [dite_eq_right outer,ite_eq_left inner,eq,box]
  have one (z : Configuration 52 a b) :
      step (literalShortCopyInstall author (literalShortCycleSuffix bank)) (literalShortCycleEmbed z)=
        literalShortCycleEmbed (step bank z) := by
    unfold step literalShortCycleEmbed
    dsimp only
    rw [row z.state (z.tapeA z.headA) (z.tapeB z.headB)]
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (literalShortCopyInstall author (literalShortCycleSuffix bank))
      (run (literalShortCopyInstall author (literalShortCycleSuffix bank)) (literalShortCycleEmbed c) t)=
      literalShortCycleEmbed (step bank (run bank c t))
    rw [ih]
    exact one _

/-- Continue an actual q50 cut on the same installed table, for
arbitrary time. The whole old B word and both heads follow the
actual Fin52 bank, and the outer long-ruler digit never changes. -/
theorem literalPackedShortCycleFromQ50 {a b : Nat} (word : 0<b)
    (old : Table 29 a (UnitRulerB b)) (author : Table 21 a b)
    (bank : Table 52 a b) (input : Configuration 102 a (UnitRulerB b))
    (first : Nat)
    (atQ50 : (run (unaryBReturnShortTable old
      (packedBFieldLiftTable (literalShortCopyInstall author (literalShortCycleSuffix bank)) word))
      input first).state=50) :
    let installed := literalShortCopyInstall author (literalShortCycleSuffix bank)
    let suffix := packedBFieldLiftTable installed word
    let T := unaryBReturnShortTable old suffix
    let R := run T input
    let x := R first
    let seed : Configuration 52 a b := ⟨0,x.tapeA,(packedBFieldProject word x).tapeB,x.headA,x.headB⟩
    ∀ t : Nat,
      let y := R (first+t)
      let z := run bank seed t
      y.state.val=50+z.state.val ∧ y.tapeA=z.tapeA ∧ y.headA=z.headA ∧ y.headB=z.headB ∧
      (packedBFieldProject word y).tapeB=z.tapeB ∧
      ∀ i : Int, unitRulerBits (y.tapeB i)=unitRulerBits (x.tapeB i) := by
  intro installed suffix T R x seed t
  let packedSeed : Configuration 73 a (UnitRulerB b) := ⟨21,x.tapeA,x.tapeB,x.headA,x.headB⟩
  have entry : x=unaryBReturnShortNewCfg packedSeed := by
    have mode : x.state=50 := atQ50
    exact congrArg (fun q : Fin 102 =>
      (⟨q,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 102 a (UnitRulerB b))) mode
  have append (u : Nat) : R (first+u)=run T x u := by
    induction u with
    | zero => rfl
    | succ u ih =>
      change step T (R (first+u))=step T (run T x u)
      rw [ih]
  have outer : R (first+t)=unaryBReturnShortNewCfg (run suffix packedSeed t) := by
    rw [append,entry]
    exact unaryBReturnShortDelegate old suffix packedSeed t
  have seedEq : packedBFieldProject word packedSeed=literalShortCycleEmbed seed := rfl
  have mid : packedBFieldProject word (run suffix packedSeed t)=literalShortCycleEmbed (run bank seed t) := by
    exact ((packedBFieldLiftRun installed word packedSeed t).trans
      (congrArg (fun z => run installed z t) seedEq)).trans
      (literalShortCycleInstalledRun author bank seed t)
  have mode := congrArg (fun c : Configuration 73 a b => c.state.val) mid
  have sameA := congrArg (fun c : Configuration 73 a b => c.tapeA) mid
  have atA := congrArg (fun c : Configuration 73 a b => c.headA) mid
  have atB := congrArg (fun c : Configuration 73 a b => c.headB) mid
  have sameB := congrArg (fun c : Configuration 73 a b => c.tapeB) mid
  change (run suffix packedSeed t).state.val=21+(run bank seed t).state.val at mode
  dsimp only
  rw [outer]
  refine ⟨?_,sameA,atA,atB,sameB,?_⟩
  · change 29+(run suffix packedSeed t).state.val=50+(run bank seed t).state.val
    omega
  · intro i
    exact packedBFieldLiftTags installed word packedSeed t i

end TwoTapes.Physical.Preparation
