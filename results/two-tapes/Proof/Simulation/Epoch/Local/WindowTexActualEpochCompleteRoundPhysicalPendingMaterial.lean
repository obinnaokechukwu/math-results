module
public import WindowTexActualEpochPreDriverCursorClock
public import WindowTexActualEpochWorkFirstReplyCut
public import TrailingOriginalObservedPrefixReplay
public import WindowTexActualEpochFirstReplyCutWorkMaterial
public import WindowTexActualOriginalRunEventClocksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- A first-arrival cut after T+1 pre-move reports consults only
the first T actual commands. The extra report after command T
is the original post-move correspondence, never an advance read. -/
theorem texEpochPreDriverCutConsultsOnlyCompletedCommands
    {p k : Nat} {Q Sym Γ : Type}
    (P : OriginalPaperPreWorkProgram p k Q Sym Γ)
    (source : CommandSchedule (OriginalPaperParallelAction k Γ)) (coins : CoinTable)
    (T fuel : Nat)
    {start finish : TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k Γ)}
    {rows : List (TrailingReport p (OriginalPaperParallelAction k Γ) (Fin k→Γ))}
    (clock : texEpochPreDriverCursorClock start)
    (observed : runTrailingToReply (originalPaperPreDriver P) source coins (T+1) fuel start=some (finish,rows)) :
    ∀ r∈rows,∀ seen,r.consulted=some seen→seen.position<T := by
  let M := originalPaperPreDriver P
  induction fuel generalizing start finish rows with
  | zero =>
    by_cases atCut : start.work.header.ordinal=T+1
    · have pair : (start,[])=(finish,rows) := Option.some.inj (by simpa [runTrailingToReply,atCut] using observed)
      have eq : []=rows := congrArg Prod.snd pair
      subst rows
      simp
    · simp [runTrailingToReply,atCut] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal=T+1
    · have pair : (start,[])=(finish,rows) := Option.some.inj (by simpa [runTrailingToReply,atCut] using observed)
      have eq : []=rows := congrArg Prod.snd pair
      subst rows
      simp
    · by_cases before : start.work.header.ordinal<T+1
      · cases step : trailingStep M source coins start with
        | none => simp [M,runTrailingToReply,atCut,before,step] at observed
        | some value =>
          obtain ⟨next,head⟩ := value
          cases tail : runTrailingToReply M source coins (T+1) fuel next with
          | none => simp [M,runTrailingToReply,atCut,before,step,tail] at observed
          | some result =>
            obtain ⟨last,rest⟩ := result
            have literal : some (last,head::rest)=some (finish,rows) := by
              simpa [M,runTrailingToReply,atCut,before,step,tail] using observed
            obtain ⟨sameFinish,sameRows⟩ := Prod.mk.inj (Option.some.inj literal)
            subst finish
            subst rows
            have stepClock := texEpochPreDriverActualStepCursorClock P source coins clock step
            have ordinal := (trailing_step_preserves_report_clock M source coins step).2.1
            have nextRows := ih stepClock.1 tail
            intro r member seen hseen
            rcases List.mem_cons.mp member with eq|h
            · subst r
              have strict := stepClock.2 seen hseen
              omega
            · exact nextRows r h seen hseen
      · simp [runTrailingToReply,atCut,before] at observed

/-- Bound all T complete original rounds by an extended actual
physical work run reaching the next pre-report; replay this exact
first report cut on a source agreeing only in the first T commands.
No requirement that command T be supplied, and no extra input read
or change of fixed physical controller. -/
theorem texEpochActualCompleteRoundCutOnOriginalPrefix
    {p k : Nat} {Q Sym Γ : Type}
    (P : OriginalPaperPreWorkProgram p k Q Sym Γ)
    (extended short : CommandSchedule (OriginalPaperParallelAction k Γ)) (coins : CoinTable)
    (paid T : Nat)
    {start finish : TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k Γ)}
    {rows : List (TrailingReport p (OriginalPaperParallelAction k Γ) (Fin k→Γ))}
    (clock : texEpochPreDriverCursorClock start)
    (actual : texUnitOriginalRunWork (originalPaperPreDriver P) extended coins paid start=some (finish,rows))
    (inside : start.work.header.ordinal≤T+1 ∧ T+1≤finish.work.header.ordinal)
    (samePrefix : ∀ i<T,extended i=short i) :
    ∃ mid before after,
      runTrailingToReply (originalPaperPreDriver P) short coins (T+1) paid start=some (mid,before) ∧
      rows=before++after ∧
      (∀ r∈before,∀ seen,r.consulted=some seen→seen.position<T) := by
  obtain ⟨mid,before,after,hPrefix,eq⟩ :=
    texEpochActualWorkHasFirstReplyCut (originalPaperPreDriver P) extended coins paid (T+1) actual inside
  have consults := texEpochPreDriverCutConsultsOnlyCompletedCommands P extended coins T paid clock hPrefix
  have replay := trailing_original_observed_run_replays_consulted_source (originalPaperPreDriver P)
    extended short coins (T+1) paid hPrefix (fun r h seen hs=>samePrefix _ (consults r h seen hs))
  exact ⟨mid,before,after,replay,eq,consults⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The original driver clock holds along the exact same physical
Work interpreter, including quiet ticks. No report or consultation
count is inferred from a separate virtual run. -/
theorem texActualEpochWorkPreservesCursorClockMaterial
    {p k : Nat} {Q Sym Γ : Type}
    (P : OriginalPaperPreWorkProgram p k Q Sym Γ)
    (source : CommandSchedule (OriginalPaperParallelAction k Γ)) (coins : CoinTable)
    (paid : Nat)
    {start finish : TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k Γ)}
    {rows : List (TrailingReport p (OriginalPaperParallelAction k Γ) (Fin k→Γ))}
    (clock : texEpochPreDriverCursorClock start)
    (actual : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (finish,rows)) :
    texEpochPreDriverCursorClock finish := by
  induction paid generalizing start finish rows with
  | zero =>
    have same : (start,([] : List (TrailingReport p (OriginalPaperParallelAction k Γ) (Fin k→Γ))))=(finish,rows) :=
      Option.some.inj actual
    have eq : start=finish := congrArg Prod.fst same
    subst finish
    exact clock
  | succ paid ih =>
    cases step : trailingStep (originalPaperPreDriver P) source coins start with
    | none => simp [texUnitOriginalRunWork,step] at actual
    | some tick =>
      obtain ⟨next,row⟩ := tick
      cases tail : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid next with
      | none => simp [texUnitOriginalRunWork,step,tail] at actual
      | some result =>
        obtain ⟨last,rest⟩ := result
        have same : (last,row::rest)=(finish,rows) :=
          Option.some.inj (by simpa [texUnitOriginalRunWork,step,tail] using actual)
        have eq : last=finish := congrArg Prod.fst same
        have rs : row::rest=rows := congrArg Prod.snd same
        subst finish
        subst rows
        exact ih (texEpochPreDriverActualStepCursorClock P source coins clock step).1 tail

/-- The actual first T+1 report cut of the same paid real run has
exactly T input consultations, T+1 physical replies, and the genuine
input-ready control phase. Replays on a source agreeing in only the
first T commands. The physical event counts are counts of the
actual rows (not supplied virtual observations). Correctness of the
logical values in the reports remains the independent virtual trace
obligation. -/
theorem texActualEpochCompleteRoundPhysicalPendingMaterial
    {k g : Nat} {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (extended short : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (paid T : Nat)
    {start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g))}
    {rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))}
    (clock : texEpochPreDriverCursorClock start)
    (initialCursor : start.cursor=0) (initialOrdinal : start.work.header.ordinal=0)
    (actual : texUnitOriginalRunWork (originalPaperPreDriver P) extended coins paid start=some (finish,rows))
    (inside : start.work.header.ordinal≤T+1 ∧ T+1≤finish.work.header.ordinal)
    (samePrefix : ∀ i<T,extended i=short i) :
    ∃ mid before after,
      runTrailingToReply (originalPaperPreDriver P) short coins (T+1) paid start=some (mid,before) ∧
      rows=before++after ∧ before.length≤paid ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) short coins before.length start=some (mid,before) ∧
      mid.cursor=T ∧ mid.work.header.ordinal=T+1 ∧
      (∃ q : Q, mid.work.header.control=.inputReady q) ∧
      texActualEventIntakeCount (texActualPhysicalEventTrace before)=T ∧
      texActualEventReplyCount (texActualPhysicalEventTrace before)=T+1 ∧
      (∀ r∈before,∀ seen,r.consulted=some seen→seen.position<T) := by
  obtain ⟨mid,before,after,cut,rowsEq,consults⟩ :=
    texEpochActualCompleteRoundCutOnOriginalPrefix P extended short coins paid T clock actual inside samePrefix
  obtain ⟨ordinal,length,work⟩ := texEpochFirstReplyCutExactWorkAndOrdinal
    (originalPaperPreDriver P) short coins (T+1) paid cut
  have cap := texEpochActualWorkCursorBoundOfConsults P short coins before.length T work (by omega) consults
  have preserved := texActualEpochWorkPreservesCursorClockMaterial P short coins before.length clock work
  have pending : mid.cursor=T ∧ (∃ q : Q,mid.work.header.control=.inputReady q) := by
    cases phase : mid.work.header.control with
    | working q =>
      have balance : mid.work.header.ordinal=mid.cursor := by
        simpa [texEpochPreDriverCursorClock,phase] using preserved
      omega
    | inputReady q =>
      have balance : mid.work.header.ordinal=mid.cursor+1 := by
        simpa [texEpochPreDriverCursorClock,phase] using preserved
      exact ⟨by omega,⟨q,rfl⟩⟩
  obtain ⟨intakes,replies⟩ := texActualOriginalRunEventClocks P short coins before.length start mid before work
  rw [initialCursor,Nat.zero_add,pending.1] at intakes
  rw [initialOrdinal,Nat.zero_add,ordinal] at replies
  exact ⟨mid,before,after,cut,rowsEq,length,work,pending.1,ordinal,pending.2,intakes.symm,replies.symm,consults⟩

end TwoTapes.Physical.Preparation
