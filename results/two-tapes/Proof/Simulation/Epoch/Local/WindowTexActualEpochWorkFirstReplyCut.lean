module
public import WindowTexUnitOriginalPortTwoPaidTicks
public import TrailingInputReportClock
public import TrailingInputPrefix

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual completed work clock used by recursive physical
calls and opening/closing may extend past the final public reply.
Its true first requested reply cut is nonetheless within that
very work run, including the literal chronological report prefix. -/
theorem texEpochActualWorkHasFirstReplyCut
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (paid cut : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (actual : texUnitOriginalRunWork M source coins paid start=some (finish,rows))
    (inside : start.work.header.ordinal≤cut ∧ cut≤finish.work.header.ordinal) :
    ∃ mid before after,
      runTrailingToReply M source coins cut paid start=some (mid,before) ∧
      rows=before++after := by
  induction paid generalizing start finish rows with
  | zero =>
    change some (start,[])=some (finish,rows) at actual
    have pair:=Option.some.inj actual
    have same : start=finish := congrArg Prod.fst pair
    have list : []=rows := congrArg Prod.snd pair
    subst finish
    have atCut : start.work.header.ordinal=cut := by omega
    refine ⟨start,[],rows,?_,rfl⟩
    simp [runTrailingToReply,atCut]
  | succ paid ih =>
    by_cases atCut : start.work.header.ordinal=cut
    · refine ⟨start,[],rows,?_,rfl⟩
      simp [runTrailingToReply,atCut]
    · have earlier : start.work.header.ordinal<cut := Nat.lt_of_le_of_ne inside.1 atCut
      cases step : trailingStep M source coins start with
      | none => simp [texUnitOriginalRunWork,step] at actual
      | some value =>
        obtain ⟨next,head⟩ := value
        cases tail : texUnitOriginalRunWork M source coins paid next with
        | none => simp [texUnitOriginalRunWork,step,tail] at actual
        | some result =>
          obtain ⟨last,rest⟩ := result
          have literal : some (last,head::rest)=some (finish,rows) := by
            simpa [texUnitOriginalRunWork,step,tail] using actual
          obtain ⟨sameFinish,sameRows⟩ := Prod.mk.inj (Option.some.inj literal)
          subst finish
          subst rows
          have ordinal := (trailing_step_preserves_report_clock M source coins step).2.2.1
          have nextLe : next.work.header.ordinal≤cut := by
            rw [ordinal]
            have h : (if head.reply.isSome then 1 else 0 : Nat)≤1 := by split <;> omega
            omega
          obtain ⟨mid,before,after,hPrefix,eq⟩ :=
            ih tail ⟨nextLe,inside.2⟩
          refine ⟨mid,head::before,after,?_,?_⟩
          · simp [runTrailingToReply,atCut,earlier,step,hPrefix]
          · rw [eq]
            rfl

/-- Causal extension on the same physical actual observation. The
full extended work run supplies the bound; no existence of a full
run on the shorter source is required or inferred. -/
theorem texEpochActualWorkFirstReplyCutOnOriginalPrefix
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (extended short : CommandSchedule Cmd) (coins : CoinTable)
    (paid cut : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (actual : texUnitOriginalRunWork M extended coins paid start=some (finish,rows))
    (inside : start.work.header.ordinal≤cut ∧ cut≤finish.work.header.ordinal)
    (samePrefix : ∀ i<cut,extended i=short i) :
    ∃ mid before after,
      runTrailingToReply M short coins cut paid start=some (mid,before) ∧
      rows=before++after := by
  obtain ⟨mid,before,after,hPrefix,eq⟩ :=
    texEpochActualWorkHasFirstReplyCut M extended coins paid cut actual inside
  have same := trailing_first_reply_cut_input_noninterference M extended short coins cut paid start samePrefix
  exact ⟨mid,before,after,same.symm.trans hPrefix,eq⟩

end TwoTapes.Physical.Preparation
