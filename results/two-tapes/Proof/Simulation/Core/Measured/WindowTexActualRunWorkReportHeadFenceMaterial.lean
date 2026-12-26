module
public import WindowTexUnitOriginalPortTwoPaidTicks
public import TrailingInputReportClock
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The original trailing report stores the actual pre-move
physical heads, on the actual paid transition. -/
theorem texActualTrailingStepReportHeadsBeforeMaterial {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    {current next : TrailingState p Q Sym Cmd} {report : TrailingReport p Cmd Reply}
    (step : trailingStep M source coins current=some (next,report)) :
    report.workHeadsBefore=current.work.header.heads :=by
  cases scanned : scannedSymbols current.work with
  | none => simp [trailingStep,scanned] at step
  | some xs =>
    cases collected : collectTrailingSample M source coins current xs with
    | none => simp [trailingStep,scanned,collected] at step
    | some picked =>
      let h:=current.work.header
      let old:=current.latch.map (fun x=>x.symbol)
      let fresh:=picked.fresh.map (fun x=>x.symbol)
      let action:=M.transition h.control old fresh xs picked.coin
      let fixed : Machine p Q Unit Sym Reply:=
        {requestsCoin:=fun _ _ _=>picked.coin.isSome
         transition:=fun _ _ _ _=>action.work}
      let out:=advance fixed (fun _ _=>picked.coin.getD false) current.work () xs
      let cursor:=if action.moveInputRight then current.cursor+1 else current.cursor
      let latch:=match picked.fresh with
        | none=>current.latch
        | some seen=>some seen
      let address:=if picked.coin.isSome then some (h.ordinal,h.nextCoin) else none
      let outState : TrailingState p Q Sym Cmd:=⟨out.1,cursor,latch⟩
      let outReport : TrailingReport p Cmd Reply:=⟨current.cursor,h.heads,h.ordinal,address,picked.fresh,out.2⟩
      have literal : trailingStep M source coins current=some (outState,outReport):=by
        simp [trailingStep,scanned,collected,outState,outReport,out,cursor,latch,address,fixed,action,h,old,fresh]; rfl
      have eq:outReport=report:=congrArg Prod.snd (Option.some.inj (literal.symm.trans step))
      exact congrArg TrailingReport.workHeadsBefore eq.symm

/-- Every recorded physical head position belongs to an actual
earlier prefix of the very same Work. No synthetic sequence of
positions or independently supplied trajectory is admitted. -/
theorem texActualRunWorkReportBeforeStateMaterial {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (paid : Nat) (start finish : TrailingState p Q Sym Cmd) (rows : List (TrailingReport p Cmd Reply))
    (actual : texUnitOriginalRunWork M source coins paid start=some (finish,rows))
    (row : TrailingReport p Cmd Reply) (present : row∈rows) :
    ∃ t, t<paid ∧ ∃ here before,
      texUnitOriginalRunWork M source coins t start=some (here,before) ∧
      row.workHeadsBefore=here.work.header.heads :=by
  induction paid generalizing start finish rows with
  | zero =>
    have eq : (start,([] : List (TrailingReport p Cmd Reply)))=(finish,rows):=Option.some.inj actual
    have rs : ([] : List (TrailingReport p Cmd Reply))=rows:=congrArg Prod.snd eq
    subst rows
    simp at present
  | succ n ih =>
    cases step : trailingStep M source coins start with
    | none => simp [texUnitOriginalRunWork,step] at actual
    | some tick =>
      obtain ⟨mid,head⟩:=tick
      cases tail : texUnitOriginalRunWork M source coins n mid with
      | none => simp [texUnitOriginalRunWork,step,tail] at actual
      | some out =>
        obtain ⟨last,rest⟩:=out
        have eq : (last,head::rest)=(finish,rows):=
          Option.some.inj (by simpa [texUnitOriginalRunWork,step,tail] using actual)
        have cfg : last=finish:=congrArg Prod.fst eq
        have rr : head::rest=rows:=congrArg Prod.snd eq
        subst finish
        subst rows
        rcases List.mem_cons.mp present with same|later
        · subst row
          exact ⟨0,Nat.zero_lt_succ _,start,[],rfl,texActualTrailingStepReportHeadsBeforeMaterial M source coins step⟩
        · obtain ⟨t,ht,here,before,actualBefore,heads⟩:=ih mid last rest tail later
          have first : texUnitOriginalRunWork M source coins 1 start=some (mid,[head]):=by
            simp [texUnitOriginalRunWork,step]
          have joined:=texUnitOriginalRunWorkJoin M source coins 1 t start mid here [head] before first actualBefore
          refine ⟨1+t,by omega,here,[head]++before,joined,heads⟩

/-- Convert measured all-prefix ownership into a bound on every
actual physical report, exactly the input used by the original
arbitrary-prefix visited-space theorem. -/
theorem texActualRunWorkReportHeadFenceMaterial {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (paid : Nat) (start finish : TrailingState p Q Sym Cmd) (rows : List (TrailingReport p Cmd Reply))
    (actual : texUnitOriginalRunWork M source coins paid start=some (finish,rows))
    (fence : (Fin p→Int)→Prop)
    (prefixFence : ∀ t≤paid,∀ here before,texUnitOriginalRunWork M source coins t start=some (here,before) →
      fence here.work.header.heads) :
    ∀ row∈rows,fence row.workHeadsBefore :=by
  intro row present
  obtain ⟨t,ht,here,before,actualBefore,heads⟩:=texActualRunWorkReportBeforeStateMaterial M source coins paid start finish rows actual row present
  rw [heads]
  exact prefixFence t (Nat.le_of_lt ht) here before actualBefore

end TwoTapes.Physical.Preparation
