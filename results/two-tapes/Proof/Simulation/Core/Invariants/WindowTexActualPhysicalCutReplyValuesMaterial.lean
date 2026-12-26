module
public import WindowTexActualOriginalRunEventClocksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Read only the report values in the actual event word. A bad
simultaneous event cannot be mistaken for a valid report. -/
def texActualEventReplyValuesMaterial {k g : Nat} (events : List (TexActualVirtualRoundEvent k g)) : List (Fin k→Fin g) :=
  events.filterMap (fun e=>match e with | .report x=>some x | _=>none)

theorem texActualExpectedEventReplyValuesMaterial {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor : Nat)
    (reports : List (Fin k→Fin g)) (events : List (TexActualVirtualRoundEvent k g))
    (actual : texActualExpectedEvents source cursor reports=some events) :
    texActualEventReplyValuesMaterial events=reports ∧ TexActualVirtualRoundEvent.bad∉events :=by
  induction reports generalizing cursor events with
  | nil =>
    have eq : ([] : List (TexActualVirtualRoundEvent k g))=events:=Option.some.inj actual
    subst events
    simp [texActualEventReplyValuesMaterial]
  | cons report tail ih =>
    cases available : source cursor with
    | none => simp [texActualExpectedEvents,available] at actual
    | some cmd =>
      cases suffix : texActualExpectedEvents source (cursor+1) tail with
      | none => simp [texActualExpectedEvents,available,suffix] at actual
      | some trace =>
        have same : TexActualVirtualRoundEvent.report report::
            TexActualVirtualRoundEvent.intake ⟨cursor,cmd⟩::trace=events:=
          Option.some.inj (by simpa only [texActualExpectedEvents,available,suffix,Option.map_some] using actual)
        subst events
        have rest:=ih (cursor+1) trace suffix
        have vals : texActualEventReplyValuesMaterial (TexActualVirtualRoundEvent.report report::TexActualVirtualRoundEvent.intake ⟨cursor,cmd⟩::trace)=report::texActualEventReplyValuesMaterial trace:=rfl
        exact ⟨vals.trans (congrArg (List.cons report) rest.1),by simp [rest.2]⟩

theorem texActualPhysicalGoodReplyValuesMaterial {p k g : Nat}
    (rows : List (TrailingReport p (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (good : TexActualVirtualRoundEvent.bad∉texActualPhysicalEventTrace rows) :
    rows.filterMap TrailingReport.reply=texActualEventReplyValuesMaterial (texActualPhysicalEventTrace rows) ∧
    (rows.filterMap TrailingReport.reply).length=texActualEventReplyCount (texActualPhysicalEventTrace rows) :=by
  induction rows with
  | nil => exact ⟨rfl,rfl⟩
  | cons row tail ih =>
    have traceEq : texActualPhysicalEventTrace (row::tail)=texActualPhysicalRoundEvents row++texActualPhysicalEventTrace tail:=rfl
    have tailGood : TexActualVirtualRoundEvent.bad∉texActualPhysicalEventTrace tail:=fun bad=>
      good (by rw [traceEq]; exact List.mem_append.mpr (Or.inr bad))
    have rest:=ih tailGood
    have len : ((row::tail).filterMap TrailingReport.reply).length=texActualEventReplyCount (texActualPhysicalEventTrace (row::tail)):=by
      rw [(texActualPhysicalEventCountsCons row tail).2]
      cases reply : row.reply <;> simp [reply,rest.2,Nat.add_comm]
    refine ⟨?_,len⟩
    cases reply : row.reply <;> cases consult : row.consulted
    · simp [traceEq,texActualPhysicalRoundEvents,reply,consult,texActualEventReplyValuesMaterial,rest.1]
    · simp [traceEq,texActualPhysicalRoundEvents,reply,consult,texActualEventReplyValuesMaterial,rest.1]
    · simp [traceEq,texActualPhysicalRoundEvents,reply,consult,texActualEventReplyValuesMaterial,rest.1]
    · exfalso
      apply good
      rw [traceEq]
      simp [texActualPhysicalRoundEvents,reply,consult]

/-- The actual first T+1 physical reports are exactly the first
T+1 reports of the actual virtual run, not just the same count.
The finite short-source cut supplies the real row prefix. -/
theorem texActualPhysicalCutReplyValuesMaterial {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor : Nat)
    (reports : List (Fin k→Fin g))
    (before after : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) (T : Nat)
    (events : texActualExpectedEvents source cursor reports=some (texActualPhysicalEventTrace (before++after)))
    (count : texActualEventReplyCount (texActualPhysicalEventTrace before)=T+1) :
    before.filterMap TrailingReport.reply=reports.take (T+1) :=by
  obtain ⟨values,good⟩:=texActualExpectedEventReplyValuesMaterial source cursor reports _ events
  have whole:=texActualPhysicalGoodReplyValuesMaterial (before++after) good
  have beforeGood : TexActualVirtualRoundEvent.bad∉texActualPhysicalEventTrace before:=fun bad=>
    good (by rw [texActualPhysicalEventTraceAppend]; exact List.mem_append.mpr (Or.inl bad))
  have left:=texActualPhysicalGoodReplyValuesMaterial before beforeGood
  have len : (before.filterMap TrailingReport.reply).length=T+1:=left.2.trans count
  have pair : before.filterMap TrailingReport.reply++after.filterMap TrailingReport.reply=reports:=by
    rw [←List.filterMap_append]
    exact whole.1.trans values
  rw [←pair,←len]
  exact List.take_left.symm

end TwoTapes.Physical.Preparation
