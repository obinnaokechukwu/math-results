module
public import WindowTexActualRunWorkPrefixJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Proper first return for the same actual joined paid Work. The
junction belongs to the right segment when that segment has a
positive remaining clock; if right has zero clock no proper prefix
can reach the junction. No state trace is supplied independently. -/
theorem texActualRunWorkJoinProperAvoidanceMaterial {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (m n : Nat) (start mid finish : TrailingState p Q Sym Cmd)
    (left right : List (TrailingReport p Cmd Reply)) (returned : TrailingState p Q Sym Cmd→Prop)
    (first : texUnitOriginalRunWork M source coins m start=some (mid,left))
    (second : texUnitOriginalRunWork M source coins n mid=some (finish,right))
    (leftAvoid : ∀ t<m,∀ z rs,texUnitOriginalRunWork M source coins t start=some (z,rs)→¬returned z)
    (rightAvoid : ∀ t<n,∀ z rs,texUnitOriginalRunWork M source coins t mid=some (z,rs)→¬returned z) :
    ∀ t<m+n,∀ z rs,texUnitOriginalRunWork M source coins t start=some (z,rs)→¬returned z := by
  intro t cap z rs actual
  by_cases inside : t<m
  · exact leftAvoid t inside z rs actual
  · let d:=t-m
    have small : d<n := by dsimp [d]; omega
    have date : d+(n-d)=n := by omega
    have rightFull : texUnitOriginalRunWork M source coins (d+(n-d)) mid=some (finish,right) := by
      rw [date]
      exact second
    obtain ⟨here,before,_after,partA,_partB,_eq⟩ :=
      texActualRunWorkSplitAtMaterial M source coins d (n-d) rightFull
    have through := texUnitOriginalRunWorkJoin M source coins m d start mid here left before first partA
    have together : m+d=t := by dsimp [d]; omega
    rw [together] at through
    have eq : here=z := congrArg Prod.fst (Option.some.inj (through.symm.trans actual))
    rw [←eq]
    exact rightAvoid d small here before partA

/-- Proper return avoidance folds the literal ordered actual measured
slot intervals on the fixed physical program. Each local edge may
pass descendant returns at other homes; the given addressed return
predicate is avoided until the final measured end. -/
theorem texActualMeasuredOrderedSlotProperAvoidanceMaterial
    {p k : Nat} {Q Sym Γ : Type}
    (P : OriginalPaperPreWorkProgram p k Q Sym Γ)
    (source : CommandSchedule (OriginalPaperParallelAction k Γ)) (coins : CoinTable)
    (slots : Nat)
    (phys : Nat→TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k Γ))
    (prePaid childPaid postPaid parentAt childAt : Nat→Nat)
    (rows : Nat→List (TrailingReport p (OriginalPaperParallelAction k Γ) (Fin k→Γ)))
    (returned : TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k Γ)→Prop)
    (parentZero : parentAt 0=0) (childZero : childAt 0=0)
    (parentStep : ∀ j,j<slots→parentAt (j+1)=parentAt j+prePaid j+2+postPaid j)
    (childStep : ∀ j,j<slots→childAt (j+1)=childAt j+childPaid j)
    (edgeWork : ∀ j,j<slots→texUnitOriginalRunWork (originalPaperPreDriver P) source coins
      (prePaid j+2+postPaid j+childPaid j) (phys j)=some (phys (j+1),rows j))
    (edgeAvoid : ∀ j,j<slots→∀ t<prePaid j+2+postPaid j+childPaid j,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (phys j)=some (z,rs)→¬returned z) :
    ∀ n≤slots,∃ rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins (parentAt n+childAt n) (phys 0)=some (phys n,rs) ∧
      (∀ t<parentAt n+childAt n,∀ z runRows,
        texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (phys 0)=some (z,runRows)→¬returned z) := by
  intro n
  induction n with
  | zero =>
    intro _bound
    have paid0 : parentAt 0+childAt 0=0 := by rw [parentZero,childZero]
    refine ⟨[],?_,?_⟩
    · rw [paid0]
      rfl
    · intro t h
      omega
  | succ n ih =>
    intro cap
    have live : n<slots := by omega
    obtain ⟨left,first,leftAvoid⟩ := ih (by omega)
    have second := edgeWork n live
    have avoid := texActualRunWorkJoinProperAvoidanceMaterial (originalPaperPreDriver P) source coins
      (parentAt n+childAt n) (prePaid n+2+postPaid n+childPaid n) (phys 0) (phys n) (phys (n+1))
      left (rows n) returned first second leftAvoid (edgeAvoid n live)
    have whole := texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins
      (parentAt n+childAt n) (prePaid n+2+postPaid n+childPaid n) (phys 0) (phys n) (phys (n+1))
      left (rows n) first second
    have bill : parentAt (n+1)+childAt (n+1)=(parentAt n+childAt n)+(prePaid n+2+postPaid n+childPaid n) := by
      rw [parentStep n live,childStep n live]
      omega
    rw [←bill] at whole avoid
    exact ⟨left++rows n,whole,avoid⟩

end TwoTapes.Physical.Preparation
