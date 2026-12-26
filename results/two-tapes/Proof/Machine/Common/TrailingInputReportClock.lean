module

public import TrailingInputPrefix

@[expose] public section

/-! The reply/cursor clock of actual Appendix B observations. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- A recorded consultation came from the scanned cursor, refers to an
already allowed position, and carries the genuine source symbol. -/
def faithfulTrailingConsultation {p : Nat} {Cmd Reply : Type}
    (source : CommandSchedule Cmd) (report : TrailingReport p Cmd Reply) : Prop :=
  ∀ seen : LatchedInput Cmd, report.consulted = some seen →
    seen.position = report.cursorBefore ∧
      seen.position ≤ report.ordinalBefore ∧ source seen.position = some seen.symbol

private theorem checked_consult_exact_tag {Cmd : Type} (source : CommandSchedule Cmd)
    {cursor ordinal : Nat} {seen : LatchedInput Cmd}
    (hSeen : checkedConsult source cursor ordinal = some seen) :
    seen.position = cursor ∧ seen.position ≤ ordinal ∧
      source seen.position = some seen.symbol := by
  by_cases legal : cursor ≤ ordinal
  · cases got : source cursor with
    | none => simp [checkedConsult, legal, got] at hSeen
    | some symbol =>
      have exactTag : (⟨cursor, symbol⟩ : LatchedInput Cmd) = seen := by
        apply Option.some.inj
        simpa [checkedConsult, legal, got] using hSeen
      cases exactTag
      exact ⟨rfl, legal, got⟩
  · simp [checkedConsult, legal] at hSeen

private theorem collected_fresh_is_exact_tag
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (current : TrailingState p Q Sym Cmd) (xs : Fin p → Sym)
    {picked : TrailingSample Cmd} {seen : LatchedInput Cmd}
    (collected : collectTrailingSample M source coins current xs = some picked)
    (fresh : picked.fresh = some seen) :
    seen.position = current.cursor ∧ seen.position ≤ current.work.header.ordinal ∧
      source seen.position = some seen.symbol := by
  have observed :
      (collectTrailingSample M source coins current xs).bind (fun sample => sample.fresh) =
        some seen := calc
    _ = (some picked).bind (fun sample => sample.fresh) := by
      exact congrArg (fun result : Option (TrailingSample Cmd) =>
        result.bind (fun sample => sample.fresh)) collected
    _ = _ := fresh
  cases request : M.firstRequest current.work.header.control
      (current.latch.map (fun x => x.symbol)) xs with
  | neither =>
    simp [collectTrailingSample, request] at observed
  | consult =>
    have through :
        (collectTrailingSample M source coins current xs).bind (fun sample => sample.fresh) =
          checkedConsult source current.cursor current.work.header.ordinal := by
      cases got : checkedConsult source current.cursor current.work.header.ordinal <;>
        simp [collectTrailingSample, request, got, Option.bind]
    exact checked_consult_exact_tag source (through.symm.trans observed)
  | coin =>
    cases consults : M.consultAfterCoin current.work.header.control
        (current.latch.map (fun x => x.symbol)) xs
        (coins current.work.header.ordinal current.work.header.nextCoin) with
    | false => simp [collectTrailingSample, request, consults] at observed
    | true =>
      have through :
          (collectTrailingSample M source coins current xs).bind (fun sample => sample.fresh) =
            checkedConsult source current.cursor current.work.header.ordinal := by
        cases got : checkedConsult source current.cursor current.work.header.ordinal <;>
          simp [collectTrailingSample, request, consults, got, Option.bind]
      exact checked_consult_exact_tag source (through.symm.trans observed)

/-- A real transition records pre-move cursor and ordinal, not the
post-move cursor or the reply printed later in the same tick. The
following ordinal advances by exactly the number of replies printed. -/
theorem trailing_step_preserves_report_clock
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable)
    {current next : TrailingState p Q Sym Cmd} {report : TrailingReport p Cmd Reply}
    (step : trailingStep M source coins current = some (next, report)) :
    report.cursorBefore = current.cursor ∧
    report.ordinalBefore = current.work.header.ordinal ∧
    next.work.header.ordinal =
      current.work.header.ordinal + (if report.reply.isSome then 1 else 0) ∧
    current.cursor ≤ next.cursor ∧ next.cursor ≤ current.cursor + 1 ∧
    faithfulTrailingConsultation source report := by
  cases scanned : scannedSymbols current.work with
  | none => simp [trailingStep, scanned] at step
  | some xs =>
    cases collected : collectTrailingSample M source coins current xs with
    | none => simp [trailingStep, scanned, collected] at step
    | some picked =>
      let h := current.work.header
      let old := current.latch.map (fun x => x.symbol)
      let fresh := picked.fresh.map (fun x => x.symbol)
      let action := M.transition h.control old fresh xs picked.coin
      let fixed : Machine p Q Unit Sym Reply :=
        { requestsCoin := fun _ _ _ => picked.coin.isSome
          transition := fun _ _ _ _ => action.work }
      let out := advance fixed (fun _ _ => picked.coin.getD false) current.work () xs
      let cursor := if action.moveInputRight then current.cursor + 1 else current.cursor
      let latch := match picked.fresh with
        | none => current.latch
        | some seen => some seen
      let address := if picked.coin.isSome then some (h.ordinal, h.nextCoin) else none
      let outState : TrailingState p Q Sym Cmd := ⟨out.1, cursor, latch⟩
      let outReport : TrailingReport p Cmd Reply :=
        ⟨current.cursor, h.heads, h.ordinal, address, picked.fresh, out.2⟩
      have literal : trailingStep M source coins current = some (outState, outReport) := by
        simp [trailingStep, scanned, collected, outState, outReport, out,
          cursor, latch, address, fixed, action, h, old, fresh] <;> rfl
      have pairEq := Option.some.inj (literal.symm.trans step)
      have stateEq : outState = next := congrArg Prod.fst pairEq
      have reportEq : outReport = report := congrArg Prod.snd pairEq
      rw [← stateEq, ← reportEq]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · change (if action.work.reply.isSome then h.ordinal + 1 else h.ordinal) =
          h.ordinal + (if action.work.reply.isSome then 1 else 0)
        cases reports : action.work.reply <;> simp
      · change current.cursor ≤ (if action.moveInputRight then current.cursor + 1 else current.cursor)
        cases moves : action.moveInputRight <;> simp
      · change (if action.moveInputRight then current.cursor + 1 else current.cursor) ≤ current.cursor + 1
        cases moves : action.moveInputRight <;> simp
      · intro seen marked
        change picked.fresh = some seen at marked
        exact collected_fresh_is_exact_tag M source coins current xs collected marked

/-- Every reported tick lies before arrival at the target reply cut.
A report list is taken only from the actual bounded interpreter, and
its old reply ordinals are nondecreasing in tick order. -/
theorem trailing_observed_reply_cut_clock
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (cut fuel : Nat)
    {start finish : TrailingState p Q Sym Cmd} {rows : List (TrailingReport p Cmd Reply)}
    (observation : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    finish.work.header.ordinal = cut ∧
    rows.Pairwise (fun a b => a.ordinalBefore ≤ b.ordinalBefore) ∧
    (∀ report ∈ rows, start.work.header.ordinal ≤ report.ordinalBefore ∧
      report.ordinalBefore < cut ∧ faithfulTrailingConsultation source report) := by
  have immediate
      (s f : TrailingState p Q Sym Cmd) (rs : List (TrailingReport p Cmd Reply))
      (isCut : s.work.header.ordinal = cut)
      (obs : some (s, []) = some (f, rs)) :
      f.work.header.ordinal = cut ∧
      rs.Pairwise (fun a b => a.ordinalBefore ≤ b.ordinalBefore) ∧
      (∀ report ∈ rs, s.work.header.ordinal ≤ report.ordinalBefore ∧
        report.ordinalBefore < cut ∧ faithfulTrailingConsultation source report) := by
    have pairEq := Option.some.inj obs
    have hf : s = f := congrArg Prod.fst pairEq
    have hrs : [] = rs := congrArg Prod.snd pairEq
    subst f
    subst rs
    exact ⟨isCut, List.Pairwise.nil, by simp⟩
  induction fuel generalizing start finish rows with
  | zero =>
    by_cases isCut : start.work.header.ordinal = cut
    · exact immediate start finish rows isCut
        (by simpa [runTrailingToReply, isCut] using observation)
    · simp [runTrailingToReply, isCut] at observation
  | succ fuel ih =>
    by_cases isCut : start.work.header.ordinal = cut
    · exact immediate start finish rows isCut
        (by simpa [runTrailingToReply, isCut] using observation)
    · by_cases beforeCut : start.work.header.ordinal < cut
      · cases actualStep : trailingStep M source coins start with
        | none => simp [runTrailingToReply, isCut, beforeCut, actualStep] at observation
        | some tick =>
          obtain ⟨next, head⟩ := tick
          cases actualTail : runTrailingToReply M source coins cut fuel next with
          | none =>
            simp [runTrailingToReply, isCut, beforeCut, actualStep, actualTail] at observation
          | some actualExit =>
            obtain ⟨last, tail⟩ := actualExit
            have literal : some (last, head :: tail) = some (finish, rows) := by
              simpa [runTrailingToReply, isCut, beforeCut, actualStep, actualTail] using observation
            have pairEq := Option.some.inj literal
            have finishEq : last = finish := congrArg Prod.fst pairEq
            have rowsEq : head :: tail = rows := congrArg Prod.snd pairEq
            rw [← finishEq, ← rowsEq]
            obtain ⟨atCut, tailOrdered, tailFacts⟩ :=
              ih (start := next) (finish := last) (rows := tail) actualTail
            obtain ⟨_, headOrdinal, nextOrdinal, _, _, headAuthentic⟩ :=
              trailing_step_preserves_report_clock M source coins actualStep
            have tickMono : start.work.header.ordinal ≤ next.work.header.ordinal := by
              rw [nextOrdinal]
              exact Nat.le_add_right _ _
            have headBeforeTail : ∀ later ∈ tail, head.ordinalBefore ≤ later.ordinalBefore := by
              intro later present
              rw [headOrdinal]
              exact Nat.le_trans tickMono (tailFacts later present).1
            refine ⟨atCut, List.pairwise_cons.mpr ⟨headBeforeTail, tailOrdered⟩, ?_⟩
            intro report present
            rcases List.mem_cons.mp present with same | inTail
            · subst report
              exact ⟨Nat.le_of_eq headOrdinal.symm,
                Nat.lt_of_le_of_lt (Nat.le_of_eq headOrdinal) beforeCut, headAuthentic⟩
            · have paid := tailFacts report inTail
              exact ⟨Nat.le_trans tickMono paid.1, paid.2⟩
      · simp [runTrailingToReply, isCut, beforeCut] at observation

end TwoTapes.TrailingInput
