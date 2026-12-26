module
public import WindowTexActualOriginalPreDriverCursorTickMaterial
public import WindowTexUnitOriginalPortTwoPaidTicks
public import TrailingInputReportClock

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- A first reply cut is itself an exact finite physical work run,
of the length of its literal returned trace. Its ordinal is exactly
the requested original cutoff, not merely at least that cutoff. -/
theorem texEpochFirstReplyCutExactWorkAndOrdinal {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (actual : runTrailingToReply M source coins cut fuel start=some (finish,rows)) :
    finish.work.header.ordinal=cut ∧ rows.length≤fuel ∧
      texUnitOriginalRunWork M source coins rows.length start=some (finish,rows) := by
  induction fuel generalizing start finish rows with
  | zero =>
    by_cases hit : start.work.header.ordinal=cut
    · have pair : (start,[])=(finish,rows) := Option.some.inj (by simpa [runTrailingToReply,hit] using actual)
      have a : start=finish := congrArg Prod.fst pair
      have b : []=rows := congrArg Prod.snd pair
      subst finish
      subst rows
      exact ⟨hit,Nat.le_refl 0,rfl⟩
    · simp [runTrailingToReply,hit] at actual
  | succ fuel ih =>
    by_cases hit : start.work.header.ordinal=cut
    · have pair : (start,[])=(finish,rows) := Option.some.inj (by simpa [runTrailingToReply,hit] using actual)
      have a : start=finish := congrArg Prod.fst pair
      have b : []=rows := congrArg Prod.snd pair
      subst finish
      subst rows
      exact ⟨hit,Nat.zero_le _,rfl⟩
    · by_cases earlier : start.work.header.ordinal<cut
      · cases step : trailingStep M source coins start with
        | none => simp [runTrailingToReply,hit,earlier,step] at actual
        | some tick =>
          obtain ⟨next,row⟩ := tick
          cases tail : runTrailingToReply M source coins cut fuel next with
          | none => simp [runTrailingToReply,hit,earlier,step,tail] at actual
          | some result =>
            obtain ⟨last,rest⟩ := result
            have pair : (last,row::rest)=(finish,rows) :=
              Option.some.inj (by simpa [runTrailingToReply,hit,earlier,step,tail] using actual)
            have a : last=finish := congrArg Prod.fst pair
            have b : row::rest=rows := congrArg Prod.snd pair
            subst finish
            subst rows
            obtain ⟨ordinal,length,work⟩ := ih tail
            refine ⟨ordinal,Nat.succ_le_succ length,?_⟩
            simp [texUnitOriginalRunWork,step,work]
      · simp [runTrailingToReply,hit,earlier] at actual

/-- The actual cursor of the original pre-driver cannot exceed the
strict known input-prefix length, since every real consulted index
is the current cursor and increments it by one. This uses the
original sampled-row authenticity, not a hypothetical command list. -/
theorem texEpochActualWorkCursorBoundOfConsults {k g : Nat} {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (paid T : Nat)
    {start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g))}
    {rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))}
    (actual : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (finish,rows))
    (initial : start.cursor≤T)
    (within : ∀ row∈rows,∀ seen,row.consulted=some seen→seen.position<T) :
    finish.cursor≤T := by
  induction paid generalizing start finish rows with
  | zero =>
    change some (start,[])=some (finish,rows) at actual
    have eq : start=finish := congrArg Prod.fst (Option.some.inj actual)
    subst finish
    exact initial
  | succ paid ih =>
    cases step : trailingStep (originalPaperPreDriver P) source coins start with
    | none => simp [texUnitOriginalRunWork,step] at actual
    | some tick =>
      obtain ⟨next,row⟩ := tick
      cases tail : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid next with
      | none => simp [texUnitOriginalRunWork,step,tail] at actual
      | some result =>
        obtain ⟨last,rest⟩ := result
        have pair : (last,row::rest)=(finish,rows) :=
          Option.some.inj (by simpa [texUnitOriginalRunWork,step,tail] using actual)
        have a : last=finish := congrArg Prod.fst pair
        have b : row::rest=rows := congrArg Prod.snd pair
        subst finish
        subst rows
        have c := texOriginalActualPreDriverCursorAtTick P source coins start next row step
        obtain ⟨repCursor,_,_,_,_,authentic⟩ :=
          trailing_step_preserves_report_clock (originalPaperPreDriver P) source coins step
        have nextBound : next.cursor≤T := by
          cases seen : row.consulted with
          | none => simpa only [seen,Option.isSome_none,Bool.false_eq_true,ite_false,Nat.add_zero,c] using initial
          | some tag =>
            have atCursor := (authentic tag seen).1
            have lt := within row (List.mem_cons_self) tag seen
            rw [repCursor] at atCursor
            have c' : next.cursor=start.cursor+1 := by
              simpa [seen] using c
            omega
        exact ih tail nextBound (fun r h tag seen=>within r (List.mem_cons_of_mem _ h) tag seen)


end TwoTapes.Physical.Preparation
