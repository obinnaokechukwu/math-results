module

public import WindowTexActualPaidHeadSpeed
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual sampled write, at its actual scanned address before
advance, preserves the selected physical field. This is a row
obligation for the real program, not a supplied equality of
future states. Unprotected cells remain fully mutable. -/
def TexActualTrailingFieldSafe {p : Nat} {Q Cmd Sym Reply V : Type}
    (D : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (x : TrailingState p Q Sym Cmd)
    (protect : Cell p→Prop) (observe : Cell p→Option Sym→V) : Prop :=
  ∀ xs,scannedSymbols x.work=some xs →
    ∀ sample,collectTrailingSample D source coins x xs=some sample →
      ∀ i : Fin p, let z : Cell p := (i,x.work.header.heads i)
        let a := D.transition x.work.header.control (x.latch.map (fun w=>w.symbol))
          (sample.fresh.map (fun w=>w.symbol)) xs sample.coin
        protect z → observe z (some (a.work.write i))=observe z (x.work.tape z)

/-- The genuine sampled physical write preserves all protected
observations, including unscanned addresses automatically.
No arbitrary write-fence assumption is made about a future state. -/
theorem texActualTrailingStepFieldFence
    {p : Nat} {Q Cmd Sym Reply V : Type}
    (D : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (protect : Cell p→Prop) (observe : Cell p→Option Sym→V)
    {x y : TrailingState p Q Sym Cmd} {r : TrailingReport p Cmd Reply}
    (actual : trailingStep D source coins x=some (y,r))
    (safe : TexActualTrailingFieldSafe D source coins x protect observe) :
    ∀ z,protect z → observe z (y.work.tape z)=observe z (x.work.tape z) := by
  intro z hz
  cases scan : scannedSymbols x.work with
  | none => simp [trailingStep,scan] at actual
  | some xs =>
    cases pick : collectTrailingSample D source coins x xs with
    | none => simp [trailingStep,scan,pick] at actual
    | some sample =>
      let h := x.work.header
      let a := D.transition h.control (x.latch.map (fun w=>w.symbol))
        (sample.fresh.map (fun w=>w.symbol)) xs sample.coin
      let fixed : Machine p Q Unit Sym Reply :=
        {requestsCoin:=fun _ _ _=>sample.coin.isSome,
         transition:=fun _ _ _ _=>a.work}
      let next := advance fixed (fun _ _=>sample.coin.getD false) x.work () xs
      let cursor := if a.moveInputRight then x.cursor+1 else x.cursor
      let latch := match sample.fresh with
        | none=>x.latch
        | some seen=>some seen
      let addr := if sample.coin.isSome then some (h.ordinal,h.nextCoin) else none
      let expected : TrailingState p Q Sym Cmd := ⟨next.1,cursor,latch⟩
      let row : TrailingReport p Cmd Reply := ⟨x.cursor,h.heads,h.ordinal,addr,sample.fresh,next.2⟩
      have literal : trailingStep D source coins x=some (expected,row) := by
        simp [trailingStep,scan,pick,expected,row,next,cursor,latch,addr,fixed,a,h]; rfl
      have eq : expected=y := congrArg Prod.fst (Option.some.inj (literal.symm.trans actual))
      rw [←eq]
      change observe z (if z.2=h.heads z.1 then some (a.work.write z.1) else x.work.tape z)=_
      by_cases atScan : z.2=h.heads z.1
      · rw [ite_eq_left atScan]
        have loc : z=(z.1,h.heads z.1) := Prod.ext rfl atScan
        have here : protect (z.1,h.heads z.1) := loc ▸ hz
        have held := safe xs scan sample pick z.1 here
        exact loc.symm ▸ held
      · rw [ite_eq_right atScan]

/-- Exact same-run field custody for every paid prefix, requiring
only each real sampled row to satisfy its region-specific field
test. This supports caller raw and header/guide projections
without freezing legitimate active data updates. -/
theorem texActualPaidRunFieldFence
    {p : Nat} {Q Cmd Sym Reply V : Type}
    (D : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (protect : Cell p→Prop) (observe : Cell p→Option Sym→V)
    (n : Nat) (start finish : TrailingState p Q Sym Cmd) (rows : List (TrailingReport p Cmd Reply))
    (actual : texUnitOriginalRunWork D source coins n start=some (finish,rows))
    (safe : ∀ t<n,∀ x rs,texUnitOriginalRunWork D source coins t start=some (x,rs) →
      TexActualTrailingFieldSafe D source coins x protect observe) :
    ∀ z,protect z → observe z (finish.work.tape z)=observe z (start.work.tape z) := by
  induction n generalizing start finish rows with
  | zero =>
    have eq : (start,([] : List (TrailingReport p Cmd Reply)))=(finish,rows) :=
      Option.some.inj actual
    have endEq : start=finish := congrArg Prod.fst eq
    rw [←endEq]
    intro z _; rfl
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
        have stepSafe := safe 0 (by omega) start [] rfl
        have one := texActualTrailingStepFieldFence D source coins protect observe step stepSafe
        have tailSafe : ∀ t<n,∀ x out,texUnitOriginalRunWork D source coins t next=some (x,out) →
            TexActualTrailingFieldSafe D source coins x protect observe := by
          intro t ht x out run
          have prefixRun : texUnitOriginalRunWork D source coins (t+1) start=some (x,r::out) := by
            simp [texUnitOriginalRunWork,step,run]
          exact safe (t+1) (by omega) x (r::out) prefixRun
        have rest := ih next last rs tail tailSafe
        intro z hz
        exact (rest z hz).trans (one z hz)

theorem texActualPaidEveryPrefixFieldFence
    {p : Nat} {Q Cmd Sym Reply V : Type}
    (D : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (protect : Cell p→Prop) (observe : Cell p→Option Sym→V)
    (n : Nat) (start : TrailingState p Q Sym Cmd)
    (safe : ∀ t<n,∀ x rs,texUnitOriginalRunWork D source coins t start=some (x,rs) →
      TexActualTrailingFieldSafe D source coins x protect observe) :
    ∀ t≤n,∀ x rs,texUnitOriginalRunWork D source coins t start=some (x,rs) →
      ∀ z,protect z → observe z (x.work.tape z)=observe z (start.work.tape z) := by
  intro t ht x rs run
  exact texActualPaidRunFieldFence D source coins protect observe t start x rs run
    (fun j hj a rows actual=>safe j (by omega) a rows actual)

end TwoTapes.Physical.Preparation
