module
public import WindowTexActualEpochFirstReplyCutWorkMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- In one actual first-reply-cut trace, a genuine emitted report
occupies exactly its original reply ordinal relative to the start
ordinal. Quiet/acceptance rows do not occupy a report-list index.
This recovers each physical report's individual correctness from
the exact chronological filterMap equality, rather than postulating
per-row replies for the finite-control internalization. -/
theorem texHierarchyActualReportIndexMaterial {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (actual : runTrailingToReply M source coins cut fuel start=some (finish,rows)):
    ∀ row∈rows,∀ value,row.reply=some value →
      (rows.filterMap TrailingReport.reply)[row.ordinalBefore-start.work.header.ordinal]?=some value :=by
  induction fuel generalizing start finish rows with
  | zero=>
    by_cases hit : start.work.header.ordinal=cut
    · have pair : (start,[])=(finish,rows):=Option.some.inj (by simpa [runTrailingToReply,hit] using actual)
      have empty : rows=[]:=(congrArg Prod.snd pair).symm
      subst rows
      simp
    · simp [runTrailingToReply,hit] at actual
  | succ fuel ih=>
    by_cases hit : start.work.header.ordinal=cut
    · have pair : (start,[])=(finish,rows):=Option.some.inj (by simpa [runTrailingToReply,hit] using actual)
      have empty : rows=[]:=(congrArg Prod.snd pair).symm
      subst rows
      simp
    · by_cases earlier : start.work.header.ordinal<cut
      · cases realStep : trailingStep M source coins start with
        | none=>simp [runTrailingToReply,hit,earlier,realStep] at actual
        | some tick=>
          obtain ⟨next,head⟩:=tick
          cases tail : runTrailingToReply M source coins cut fuel next with
          | none=>simp [runTrailingToReply,hit,earlier,realStep,tail] at actual
          | some result=>
            obtain ⟨last,rest⟩:=result
            have pair : (last,head::rest)=(finish,rows):=Option.some.inj (by simpa [runTrailingToReply,hit,earlier,realStep,tail] using actual)
            have listEq : rows=head::rest:=(congrArg Prod.snd pair).symm
            subst rows
            have stepClock:=trailing_step_preserves_report_clock M source coins realStep
            have headOrd:=stepClock.2.1
            have nextOrd:=stepClock.2.2.1
            have restClock:=trailing_observed_reply_cut_clock M source coins cut fuel tail
            intro row member value reply
            rcases List.mem_cons.mp member with eq|member
            · subst row
              rw [headOrd,Nat.sub_self]
              simp [reply]
            · have lower: next.work.header.ordinal≤row.ordinalBefore:=(restClock.2.2 row member).1
              have indexed:=ih tail row member value reply
              cases h : head.reply with
              | none=>
                have unchanged : next.work.header.ordinal=start.work.header.ordinal:=by simpa [h] using nextOrd
                simpa only [List.filterMap_cons,h,unchanged] using indexed
              | some first=>
                have advanced : next.work.header.ordinal=start.work.header.ordinal+1:=by simpa [h] using nextOrd
                have index : row.ordinalBefore-start.work.header.ordinal=(row.ordinalBefore-next.work.header.ordinal)+1:=by omega
                rw [index]
                simpa only [List.filterMap_cons,h,List.getElem?_cons_succ] using indexed
      · simp [runTrailingToReply,hit,earlier] at actual

end TwoTapes.Physical.Preparation
