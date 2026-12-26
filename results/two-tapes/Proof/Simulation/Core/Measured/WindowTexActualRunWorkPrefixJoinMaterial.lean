module
public import WindowTexUnitOriginalPortTwoPaidTicks
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Split the authentic original paid Work at the literal first
clock. Both pieces are executions of the same machine, schedule and
coins, with the exact actual middle state and report concatenation.
This is the inverse of the genuine native forward Work join. -/
theorem texActualRunWorkSplitAtMaterial {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (first second : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (actual : texUnitOriginalRunWork M source coins (first+second) start=some (finish,rows)) :
    ∃ mid before after,
      texUnitOriginalRunWork M source coins first start=some (mid,before) ∧
      texUnitOriginalRunWork M source coins second mid=some (finish,after) ∧
      rows=before++after := by
  induction first generalizing start finish rows with
  | zero =>
    refine ⟨start,[],rows,rfl,?_,rfl⟩
    simpa only [Nat.zero_add] using actual
  | succ first ih =>
    have date : first+1+second=first+second+1 := by omega
    rw [date] at actual
    cases step : trailingStep M source coins start with
    | none => simp [texUnitOriginalRunWork,step] at actual
    | some tick =>
      obtain ⟨next,row⟩ := tick
      cases tail : texUnitOriginalRunWork M source coins (first+second) next with
      | none => simp [texUnitOriginalRunWork,step,tail] at actual
      | some outcome =>
        obtain ⟨last,rest⟩ := outcome
        have pair : (last,row::rest)=(finish,rows) :=
          Option.some.inj (by simpa [texUnitOriginalRunWork,step,tail] using actual)
        obtain ⟨lastEq,rowsEq⟩ := Prod.mk.inj pair
        subst finish
        subst rows
        obtain ⟨mid,before,after,partA,partB,eq⟩ := ih tail
        refine ⟨mid,row::before,after,?_,partB,?_⟩
        · simp [texUnitOriginalRunWork,step,partA]
        · rw [eq]
          rfl

/-- If both actual adjacent segments preserve the addressed frame
fence at every paid prefix, the concatenated actual Work preserves
that fence at every prefix too. In the second segment use the
actual split and deterministic Work result, not a separately
postulated prefix or a different simulation. -/
theorem texActualRunWorkJoinEveryPrefixMaterial {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (m n : Nat) (start mid finish : TrailingState p Q Sym Cmd)
    (left right : List (TrailingReport p Cmd Reply)) (fence : TrailingState p Q Sym Cmd→Prop)
    (first : texUnitOriginalRunWork M source coins m start=some (mid,left))
    (second : texUnitOriginalRunWork M source coins n mid=some (finish,right))
    (leftFence : ∀ t≤m,∀ z rs,texUnitOriginalRunWork M source coins t start=some (z,rs)→fence z)
    (rightFence : ∀ t≤n,∀ z rs,texUnitOriginalRunWork M source coins t mid=some (z,rs)→fence z) :
    texUnitOriginalRunWork M source coins (m+n) start=some (finish,left++right) ∧
    (∀ t≤m+n,∀ z rs,texUnitOriginalRunWork M source coins t start=some (z,rs)→fence z) := by
  refine ⟨texUnitOriginalRunWorkJoin M source coins m n start mid finish left right first second,?_⟩
  intro t cap z rs actual
  by_cases inside : t≤m
  · exact leftFence t inside z rs actual
  · let d:=t-m
    have small : d≤n := by dsimp [d]; omega
    have date : d+(n-d)=n := by omega
    have rightFull : texUnitOriginalRunWork M source coins (d+(n-d)) mid=some (finish,right) := by
      rw [date]
      exact second
    obtain ⟨here,before,after,partA,_partB,_eq⟩ :=
      texActualRunWorkSplitAtMaterial M source coins d (n-d) rightFull
    have through := texUnitOriginalRunWorkJoin M source coins m d start mid here left before first partA
    have together : m+d=t := by dsimp [d]; omega
    rw [together] at through
    have eq : here=z := congrArg Prod.fst (Option.some.inj (through.symm.trans actual))
    rw [←eq]
    exact rightFence d small here before partA

end TwoTapes.Physical.Preparation
