module
public import WindowTexActualOriginalPreDriverCursorTickMaterial
public import WindowTexActualVirtualEventChronologyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- A bad simultaneous row counts as one consultation and one reply,
rather than erasing either physical event. The expected trace never
contains such a row, so its equality enforces the proper order. -/
def texActualEventIntakeCount {k g : Nat} : List (TexActualVirtualRoundEvent k g)→Nat
  | [] => 0
  | e::es =>
    (match e with | .report _=>0 | .intake _=>1 | .bad=>1)+texActualEventIntakeCount es

def texActualEventReplyCount {k g : Nat} : List (TexActualVirtualRoundEvent k g)→Nat
  | [] => 0
  | e::es =>
    (match e with | .report _=>1 | .intake _=>0 | .bad=>1)+texActualEventReplyCount es

theorem texActualPhysicalEventCountsCons {p k g : Nat}
    (r : TrailingReport p (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
    (rows : List (TrailingReport p (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    texActualEventIntakeCount (texActualPhysicalEventTrace (r::rows))=
      (if r.consulted.isSome then 1 else 0)+texActualEventIntakeCount (texActualPhysicalEventTrace rows) ∧
    texActualEventReplyCount (texActualPhysicalEventTrace (r::rows))=
      (if r.reply.isSome then 1 else 0)+texActualEventReplyCount (texActualPhysicalEventTrace rows) := by
  cases consult : r.consulted <;> cases reply : r.reply <;>
    simp [texActualPhysicalEventTrace,texActualPhysicalRoundEvents,consult,reply,
      texActualEventIntakeCount,texActualEventReplyCount]

/-- The genuine original driver's actual bounded Work has exactly
the cursor and ordinal increments of its own physical event trace.
Neither count is imposed by a separately chosen virtual trajectory. -/
theorem texActualOriginalRunEventClocks {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (n : Nat) (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (actual : texUnitOriginalRunWork (originalPaperPreDriver P) source coins n start=some (finish,rows)) :
    finish.cursor=start.cursor+texActualEventIntakeCount (texActualPhysicalEventTrace rows) ∧
    finish.work.header.ordinal=start.work.header.ordinal+texActualEventReplyCount (texActualPhysicalEventTrace rows) := by
  induction n generalizing start rows with
  | zero =>
    have same : (start,([] : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))))=
        (finish,rows) := Option.some.inj actual
    have cfg : start=finish := congrArg Prod.fst same
    have rs : ([] : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))=rows :=
      congrArg Prod.snd same
    subst start
    subst rows
    simp [texActualPhysicalEventTrace,texActualEventIntakeCount,texActualEventReplyCount]
  | succ n ih =>
    cases step : trailingStep (originalPaperPreDriver P) source coins start with
    | none => simp [texUnitOriginalRunWork,step] at actual
    | some pair =>
      obtain ⟨mid,r⟩:=pair
      cases tail : texUnitOriginalRunWork (originalPaperPreDriver P) source coins n mid with
      | none => simp [texUnitOriginalRunWork,step,tail] at actual
      | some pair =>
        obtain ⟨last,rs⟩:=pair
        have same : (last,r::rs)=(finish,rows) := by
          apply Option.some.inj
          simpa [texUnitOriginalRunWork,step,tail] using actual
        have cfg : last=finish := congrArg Prod.fst same
        have rowEq : r::rs=rows := congrArg Prod.snd same
        subst last
        subst rows
        have rest:=ih mid rs tail
        have cursor:=texOriginalActualPreDriverCursorAtTick P source coins start mid r step
        have ordinal:=(trailing_step_preserves_report_clock (originalPaperPreDriver P) source coins step).2.2.1
        have counts:=texActualPhysicalEventCountsCons r rs
        constructor
        · rw [rest.1,cursor,counts.1,Nat.add_assoc]
        · rw [rest.2,ordinal,counts.2,Nat.add_assoc]

/-- Each actual virtual report has exactly one following expected
consultation at its original source position. The event counts of
the entire expected word therefore both equal the report-list length. -/
theorem texActualExpectedEventCounts {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor : Nat)
    (reports : List (Fin k→Fin g)) (events : List (TexActualVirtualRoundEvent k g))
    (actual : texActualExpectedEvents source cursor reports=some events) :
    texActualEventIntakeCount events=reports.length ∧ texActualEventReplyCount events=reports.length := by
  induction reports generalizing cursor events with
  | nil =>
    have same : ([] : List (TexActualVirtualRoundEvent k g))=events := Option.some.inj actual
    subst events
    exact ⟨rfl,rfl⟩
  | cons report tail ih =>
    cases available : source cursor with
    | none => simp [texActualExpectedEvents,available] at actual
    | some cmd =>
      cases suffix : texActualExpectedEvents source (cursor+1) tail with
      | none => simp [texActualExpectedEvents,available,suffix] at actual
      | some trace =>
        have same : TexActualVirtualRoundEvent.report report ::
            TexActualVirtualRoundEvent.intake ⟨cursor,cmd⟩ :: trace=events := by
          apply Option.some.inj
          simpa only [texActualExpectedEvents,available,suffix,Option.map_some] using actual
        subst events
        have rest:=ih (cursor+1) trace suffix
        simp only [texActualEventIntakeCount,texActualEventReplyCount,List.length_cons,rest.1,rest.2]
        omega

end TwoTapes.Physical.Preparation
