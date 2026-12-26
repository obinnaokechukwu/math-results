module

public import WindowTexUnitOriginalPortTwoPaidTicks
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Each paid physical transition moves each actual work head by
at most one cell. This reads the actual pre-driver transition
and literal advance, not a virtual action or estimated cost. -/
theorem texActualTrailingStepHeadUnitSpeed
    {p : Nat} {Q Cmd Sym Reply : Type}
    (D : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) {x y : TrailingState p Q Sym Cmd}
    {r : TrailingReport p Cmd Reply}
    (actual : trailingStep D source coins x=some (y,r)) (i : Fin p) :
    x.work.header.heads i-1≤y.work.header.heads i ∧
    y.work.header.heads i≤x.work.header.heads i+1 := by
  cases scan : scannedSymbols x.work with
  | none => simp [trailingStep,scan] at actual
  | some xs =>
    cases pick : collectTrailingSample D source coins x xs with
    | none => simp [trailingStep,scan,pick] at actual
    | some sample =>
      let h := x.work.header
      let a := D.transition h.control (x.latch.map (fun z=>z.symbol))
        (sample.fresh.map (fun z=>z.symbol)) xs sample.coin
      let fixed : Machine p Q Unit Sym Reply :=
        {requestsCoin:=fun _ _ _=>sample.coin.isSome,
         transition:=fun _ _ _ _=>a.work}
      let next := advance fixed (fun _ _=>sample.coin.getD false) x.work () xs
      let cursor := if a.moveInputRight then x.cursor+1 else x.cursor
      let latch := match sample.fresh with
        | none => x.latch
        | some seen => some seen
      let address := if sample.coin.isSome then some (h.ordinal,h.nextCoin) else none
      let expected : TrailingState p Q Sym Cmd := ⟨next.1,cursor,latch⟩
      let row : TrailingReport p Cmd Reply := ⟨x.cursor,h.heads,h.ordinal,address,sample.fresh,next.2⟩
      have literal : trailingStep D source coins x=some (expected,row) := by
        simp [trailingStep,scan,pick,expected,row,next,cursor,latch,address,fixed,a,h]; rfl
      have eq : expected=y := congrArg Prod.fst (Option.some.inj (literal.symm.trans actual))
      rw [←eq]
      change h.heads i-1≤h.heads i+(a.work.move i).offset ∧
        h.heads i+(a.work.move i).offset≤h.heads i+1
      cases move : a.work.move i <;> (simp only [Motion.offset]; omega)

/-- Every actual n-tick work run satisfies the signed displacement
bound from its own initial heads. No assumption on endpoint
mode, tape contents, commands, or actual virtual round count. -/
theorem texActualRunWorkHeadSpeed
    {p : Nat} {Q Cmd Sym Reply : Type}
    (D : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (n : Nat) (start finish : TrailingState p Q Sym Cmd)
    (rows : List (TrailingReport p Cmd Reply))
    (actual : texUnitOriginalRunWork D source coins n start=some (finish,rows))
    (i : Fin p) :
    start.work.header.heads i-Int.ofNat n≤finish.work.header.heads i ∧
    finish.work.header.heads i≤start.work.header.heads i+Int.ofNat n := by
  induction n generalizing start finish rows with
  | zero =>
    have eq : (start,([] : List (TrailingReport p Cmd Reply)))=(finish,rows) :=
      Option.some.inj actual
    have endEq : start=finish := congrArg Prod.fst eq
    rw [←endEq]
    simp
  | succ n ih =>
    cases step : trailingStep D source coins start with
    | none => simp [texUnitOriginalRunWork,step] at actual
    | some pair =>
      obtain ⟨next,r⟩ := pair
      cases tail : texUnitOriginalRunWork D source coins n next with
      | none => simp [texUnitOriginalRunWork,step,tail] at actual
      | some pair =>
        obtain ⟨last,rs⟩ := pair
        have same : (last,r::rs)=(finish,rows) := by
          apply Option.some.inj
          simpa [texUnitOriginalRunWork,step,tail] using actual
        have endEq : last=finish := congrArg Prod.fst same
        have rowEq : r::rs=rows := congrArg Prod.snd same
        subst finish
        subst rows
        have one := texActualTrailingStepHeadUnitSpeed D source coins step i
        have rest := ih next last rs tail
        have hCast : Int.ofNat (n+1) = Int.ofNat n+1 := rfl
        rw [hCast]
        omega

end TwoTapes.Physical.Preparation
