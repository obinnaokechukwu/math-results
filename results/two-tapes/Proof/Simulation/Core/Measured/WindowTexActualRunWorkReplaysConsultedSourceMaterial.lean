module
public import WindowTexActualRunWorkPrefixJoinMaterial
public import TrailingOriginalObservedPrefixReplay

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Every paid Work prefix, not only a reply-cut prefix, replays
on a source agreeing at its actual consulted positions. The same
physical states, latch, coin address and chronological reports are
retained by the genuine original one-tick replay theorem. -/
theorem texActualRunWorkReplaysConsultedSourceMaterial {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (left right : CommandSchedule Cmd) (coins : CoinTable)
    (paid : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (actual : texUnitOriginalRunWork M left coins paid start=some (finish,rows))
    (agree : ∀ row∈rows,∀ seen,row.consulted=some seen→left seen.position=right seen.position) :
    texUnitOriginalRunWork M right coins paid start=some (finish,rows) :=by
  induction paid generalizing start finish rows with
  | zero => exact actual
  | succ paid ih =>
    cases step : trailingStep M left coins start with
    | none => simp [texUnitOriginalRunWork,step] at actual
    | some tick =>
      obtain ⟨next,row⟩:=tick
      cases suffix : texUnitOriginalRunWork M left coins paid next with
      | none => simp [texUnitOriginalRunWork,step,suffix] at actual
      | some outcome =>
        obtain ⟨last,tail⟩:=outcome
        have pair : (last,row::tail)=(finish,rows):=
          Option.some.inj (by simpa [texUnitOriginalRunWork,step,suffix] using actual)
        obtain ⟨endEq,rowEq⟩:=Prod.mk.inj pair
        subst finish
        subst rows
        have otherStep:=trailing_original_step_replays_consulted_source M left right coins step
          (agree row List.mem_cons_self)
        have otherTail:=ih suffix (fun r hr=>agree r (List.mem_cons_of_mem row hr))
        simp [texUnitOriginalRunWork,otherStep,otherTail]

end TwoTapes.Physical.Preparation
