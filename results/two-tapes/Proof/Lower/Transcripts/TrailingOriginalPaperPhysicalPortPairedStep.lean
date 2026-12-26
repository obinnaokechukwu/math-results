module

public import TrailingOriginalPaperPhysicalPortSamplePair
public import TrailingOriginalPaperPhysicalStepProjection

@[expose] public section

/-! One literal physical successor pair. A working output is tied to
the actual retained source symbol and the one shifted raw report. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

structure OriginalPaperPhysicalPortRowLink
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (source : CommandSchedule (StoreTuple κ))
    (raw rawNext : OriginalPaperPhysicalRawState p κ Q Sym Γ)
    (store storeNext : OriginalPaperPhysicalStoreState p κ Q Sym)
    (rawReport : TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ))
    (storeReport : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) : Prop where
  next : OriginalPaperPhysicalPortLink source rawNext storeNext
  billedIntake : rawNext.cursor = raw.cursor + (if rawReport.consulted.isSome then 1 else 0)
  alignedIntake : rawReport.consulted.isSome = storeReport.consulted.isSome
  firstArrival : ∀ m : Nat, store.work.header.ordinal < m →
    storeNext.work.header.ordinal = m → rawNext.cursor = m
  converted : ∀ y, storeReport.reply = some y →
    ∃ command : StoreTuple κ, ∃ seen : Fin κ → Γ,
      source storeReport.ordinalBefore = some command ∧
      rawReport.ordinalBefore = storeReport.ordinalBefore + 1 ∧
      rawReport.reply = some seen ∧
      y = originalVirtualStoreReportReply encode command seen

private def paperPortSelectedAction {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (s : TrailingState p Q Sym Cmd)
    (xs : Fin p → Sym) (sm : TrailingSample Cmd) : TrailingAction p Q Sym Reply :=
  M.transition s.work.header.control (s.latch.map (fun v => v.symbol))
    (sm.fresh.map (fun v => v.symbol)) xs sm.coin

private structure PaperPortFields {p : Nat} {Q Cmd Sym Reply : Type}
    (s next : TrailingState p Q Sym Cmd) (report : TrailingReport p Cmd Reply)
    (sm : TrailingSample Cmd) (a : TrailingAction p Q Sym Reply) : Prop where
  control : next.work.header.control = a.work.control
  heads : next.work.header.heads = (fun i => s.work.header.heads i + (a.work.move i).offset)
  ordinal : next.work.header.ordinal =
    (if a.work.reply.isSome then s.work.header.ordinal + 1 else s.work.header.ordinal)
  tape : next.work.tape = (fun c =>
    if c.2 = s.work.header.heads c.1 then some (a.work.write c.1) else s.work.tape c)
  cursor : next.cursor = (if a.moveInputRight then s.cursor + 1 else s.cursor)
  reportOrdinal : report.ordinalBefore = s.work.header.ordinal
  consulted : report.consulted = sm.fresh
  reply : report.reply = a.work.reply

private theorem paper_port_fields
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (s next : TrailingState p Q Sym Cmd) (report : TrailingReport p Cmd Reply)
    (xs : Fin p → Sym) (sm : TrailingSample Cmd)
    (work : scannedSymbols s.work = some xs)
    (sample : collectTrailingSample M source coins s xs = some sm)
    (step : trailingStep M source coins s = some (next, report)) :
    PaperPortFields s next report sm (paperPortSelectedAction M s xs sm) := by
  rcases original_paper_physical_step_projection M source coins s next report xs sm
      work sample step with ⟨control, heads, ordinal, _, tape, cursor, _, _, _, before, _, seen, reply⟩
  exact ⟨control, heads, ordinal, tape, cursor, before, seen, reply⟩

private theorem paper_port_same_physical
    {p κ : Nat} {Q Sym Γ : Type} {source : CommandSchedule (StoreTuple κ)}
    {raw rawNext : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store storeNext : OriginalPaperPhysicalStoreState p κ Q Sym}
    {rr : TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ)}
    {sr : TrailingReport p (StoreTuple κ) (Fin κ → Bool)}
    {rsm : TrailingSample (OriginalPaperParallelAction κ Γ)}
    {ssm : TrailingSample (StoreTuple κ)}
    {ra : TrailingAction p (OriginalPaperPreDriverPhase Q) Sym (Fin κ → Γ)}
    {sa : TrailingAction p (OriginalPaperStorePortPhase Q κ) Sym (Fin κ → Bool)}
    (link : OriginalPaperPhysicalPortLink source raw store)
    (r : PaperPortFields raw rawNext rr rsm ra) (s : PaperPortFields store storeNext sr ssm sa)
    (move : ra.work.move = sa.work.move) (write : ra.work.write = sa.work.write) :
    rawNext.work.header.heads = storeNext.work.header.heads ∧ rawNext.work.tape = storeNext.work.tape := by
  constructor
  · rw [r.heads, s.heads, link.heads, move]
  · rw [r.tape, s.tape, link.heads, link.tape, write]

private theorem paper_port_work_has_no_intake
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (store : OriginalPaperPhysicalStoreState p κ Q Sym)
    (xs : Fin p → Sym) (b ask : Bool) (sm : TrailingSample (StoreTuple κ))
    (req : (originalPaperStorePreAdapter program encode dummy).firstRequest
      store.work.header.control (store.latch.map (fun v => v.symbol)) xs =
        originalPaperPortCoinRequest ask)
    (sample : collectTrailingSample (originalPaperStorePreAdapter program encode dummy)
      source (fun _ _ => b) store xs = some sm) :
    sm.fresh = none := by
  have selected : collectTrailingSample (originalPaperStorePreAdapter program encode dummy)
      source (fun _ _ => b) store xs =
        some (⟨none, if ask then some b else none⟩ : TrailingSample (StoreTuple κ)) := by
    cases ask with
    | false =>
        simp only [collectTrailingSample, req]
        rfl
    | true =>
        simp only [collectTrailingSample, req]
        rfl
  exact congrArg TrailingSample.fresh (Option.some.inj (sample.symm.trans selected))

private theorem paper_port_ready_has_intake
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (store : OriginalPaperPhysicalStoreState p κ Q Sym)
    (xs : Fin p → Sym) (b : Bool) (sm : TrailingSample (StoreTuple κ)) (q : Q)
    (control : store.work.header.control = .inputReady q)
    (cursor : store.cursor = store.work.header.ordinal)
    (sample : collectTrailingSample (originalPaperStorePreAdapter program encode dummy)
      source (fun _ _ => b) store xs = some sm) :
    ∃ c, source store.work.header.ordinal = some c ∧
      sm = ⟨some ⟨store.work.header.ordinal, c⟩, none⟩ := by
  have request : (originalPaperStorePreAdapter program encode dummy).firstRequest
      store.work.header.control (store.latch.map (fun v => v.symbol)) xs = .consult := by
    rw [control]
    all_goals rfl
  have lookup : checkedConsult source store.cursor store.work.header.ordinal =
      (source store.work.header.ordinal).map (fun c => ⟨store.work.header.ordinal,c⟩) := by
    rw [cursor]
    simp only [checkedConsult, ite_eq_left (Nat.le_refl _)]
  cases seen : source store.work.header.ordinal with
  | none =>
      have failed : collectTrailingSample (originalPaperStorePreAdapter program encode dummy)
          source (fun _ _ => b) store xs = none := by
        simp only [collectTrailingSample, request, lookup, seen]
        all_goals rfl
      cases (sample.symm.trans failed)
  | some c =>
      have accepted : collectTrailingSample (originalPaperStorePreAdapter program encode dummy)
          source (fun _ _ => b) store xs =
          some (⟨some ⟨store.work.header.ordinal,c⟩, none⟩ : TrailingSample (StoreTuple κ)) := by
        simp only [collectTrailingSample, request, lookup, seen]
        all_goals rfl
      refine ⟨c, ?_, Option.some.inj (sample.symm.trans accepted)⟩
      first | exact seen | rfl

/-- Any two actual successful steps of the paired original
controllers preserve the complete physical/phase link. In particular
no tape equality or source command is supplied for their successors. -/
theorem original_paper_physical_port_paired_step
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ))
    {raw rawNext : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store storeNext : OriginalPaperPhysicalStoreState p κ Q Sym}
    {rawReport : TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ)}
    {storeReport : TrailingReport p (StoreTuple κ) (Fin κ → Bool)}
    (pair : OriginalPaperPhysicalPortLink source raw store) (b : Bool)
    (rawStep : trailingStep (originalPaperPreDriver program)
      (originalPaperCompiledPreSource encode dummy source) (fun _ _ => b) raw =
        some (rawNext, rawReport))
    (storeStep : trailingStep (originalPaperStorePreAdapter program encode dummy)
      source (fun _ _ => b) store = some (storeNext, storeReport)) :
    OriginalPaperPhysicalPortRowLink encode source raw rawNext store storeNext rawReport storeReport := by
  have sameScan := original_paper_physical_port_same_scan pair
  cases hw : scannedSymbols store.work with
  | none =>
      have failed : trailingStep (originalPaperStorePreAdapter program encode dummy)
          source (fun _ _ => b) store = none := by simp [trailingStep, hw]
      cases (storeStep.symm.trans failed)
  | some xs =>
    have rawScan : scannedSymbols raw.work = some xs := sameScan.trans hw
    cases hsm : collectTrailingSample (originalPaperStorePreAdapter program encode dummy)
        source (fun _ _ => b) store xs with
    | none =>
        have failed : trailingStep (originalPaperStorePreAdapter program encode dummy)
            source (fun _ _ => b) store = none := by simp [trailingStep, hw, hsm]
        cases (storeStep.symm.trans failed)
    | some sm =>
      have same := original_paper_physical_port_same_sample program encode dummy source pair xs b
      have rawSample : collectTrailingSample (originalPaperPreDriver program)
          (originalPaperCompiledPreSource encode dummy source) (fun _ _ => b) raw xs =
          some (originalPaperPhysicalMapSample encode dummy sm) :=
        same.trans (congrArg (fun (o : Option (TrailingSample (StoreTuple κ))) =>
          o.map (originalPaperPhysicalMapSample encode dummy)) hsm)
      have rFields := paper_port_fields (originalPaperPreDriver program)
        (originalPaperCompiledPreSource encode dummy source) (fun _ _ => b)
        raw rawNext rawReport xs (originalPaperPhysicalMapSample encode dummy sm) rawScan rawSample rawStep
      have sFields := paper_port_fields (originalPaperStorePreAdapter program encode dummy)
        source (fun _ _ => b) store storeNext storeReport xs sm hw hsm storeStep
      have phase := pair.phase
      cases hr : raw.work.header.control with
      | working qr =>
        cases hs : store.work.header.control with
        | boot qs =>
          simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phase
          obtain ⟨same, oldRaw, oldStore, inputRaw, inputStore⟩ := phase
          subst qs
          have req : (originalPaperStorePreAdapter program encode dummy).firstRequest
              store.work.header.control (store.latch.map (fun v => v.symbol)) xs =
                originalPaperPortCoinRequest (program.asks qr xs) := by rw [hs]; all_goals rfl
          have noRead := paper_port_work_has_no_intake program encode dummy source store xs b
            (program.asks qr xs) sm req hsm
          let tick := program.workTick qr xs sm.coin
          have rawAction : paperPortSelectedAction (originalPaperPreDriver program) raw xs
              (originalPaperPhysicalMapSample encode dummy sm) =
                originalPaperPreWorkLift tick := by
            unfold paperPortSelectedAction
            rw [hr]
            all_goals rfl
          have storeAction : paperPortSelectedAction (originalPaperStorePreAdapter program encode dummy)
              store xs sm = originalPaperStoreBootLift tick := by
            unfold paperPortSelectedAction
            rw [hs]
            all_goals rfl
          rw [rawAction] at rFields
          rw [storeAction] at sFields
          have rawRead : rawReport.consulted = none :=
            rFields.consulted.trans (by simp [originalPaperPhysicalMapSample, noRead])
          have storeRead : storeReport.consulted = none := sFields.consulted.trans noRead
          have rawCursor : rawNext.cursor = raw.cursor := rFields.cursor
          cases out : tick.reply with
          | none =>
            obtain ⟨heads, tape⟩ := paper_port_same_physical pair rFields sFields rfl rfl
            have rCtl : rawNext.work.header.control = .working tick.control := by
              simpa [originalPaperPreWorkLift, out] using rFields.control
            have sCtl : storeNext.work.header.control = .boot tick.control := by
              simpa [originalPaperStoreBootLift, out] using sFields.control
            have rOrd : rawNext.work.header.ordinal = raw.work.header.ordinal := by
              simpa [originalPaperPreWorkLift, out] using rFields.ordinal
            have sOrd : storeNext.work.header.ordinal = store.work.header.ordinal := sFields.ordinal
            have sCursor : storeNext.cursor = store.cursor := sFields.cursor
            have sReply : storeReport.reply = none := sFields.reply
            refine ⟨⟨heads, tape, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp only [originalPaperPhysicalPortPhaseRelation, rCtl, sCtl]
              exact ⟨True.intro, by omega, by omega, by omega, by omega⟩
            · simpa [rawRead] using rawCursor
            · rw [rawRead, storeRead]
              rfl
            · intro m before arrived
              omega
            · intro y printed
              cases (sReply.symm.trans printed)
          | some output =>
            obtain ⟨heads, tape⟩ := paper_port_same_physical pair rFields sFields rfl rfl
            have rCtl : rawNext.work.header.control = .inputReady tick.control := by
              simpa [originalPaperPreWorkLift, out] using rFields.control
            have sCtl : storeNext.work.header.control = .inputReady tick.control := by
              simpa [originalPaperStoreBootLift, out] using sFields.control
            have rOrd : rawNext.work.header.ordinal = raw.work.header.ordinal + 1 := by
              simpa [originalPaperPreWorkLift, out] using rFields.ordinal
            have sOrd : storeNext.work.header.ordinal = store.work.header.ordinal := sFields.ordinal
            have sCursor : storeNext.cursor = store.cursor := sFields.cursor
            have sReply : storeReport.reply = none := sFields.reply
            refine ⟨⟨heads, tape, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp only [originalPaperPhysicalPortPhaseRelation, rCtl, sCtl]
              exact ⟨True.intro, by omega, by omega, by omega⟩
            · simpa [rawRead] using rawCursor
            · rw [rawRead, storeRead]
              rfl
            · intro m before arrived
              omega
            · intro y printed
              cases (sReply.symm.trans printed)
        | inputReady qs =>
          simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phase
        | working qs command =>
          simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phase
          obtain ⟨same, oldRaw, inputRaw, inputStore, retained⟩ := phase
          subst qs
          have req : (originalPaperStorePreAdapter program encode dummy).firstRequest
              store.work.header.control (store.latch.map (fun v => v.symbol)) xs =
                originalPaperPortCoinRequest (program.asks qr xs) := by rw [hs]; all_goals rfl
          have noRead := paper_port_work_has_no_intake program encode dummy source store xs b
            (program.asks qr xs) sm req hsm
          let tick := program.workTick qr xs sm.coin
          have rawAction : paperPortSelectedAction (originalPaperPreDriver program) raw xs
              (originalPaperPhysicalMapSample encode dummy sm) =
                originalPaperPreWorkLift tick := by
            unfold paperPortSelectedAction
            rw [hr]
            all_goals rfl
          have storeAction : paperPortSelectedAction (originalPaperStorePreAdapter program encode dummy)
              store xs sm = originalPaperStoreWorkLift encode command tick := by
            unfold paperPortSelectedAction
            rw [hs]
            all_goals rfl
          rw [rawAction] at rFields
          rw [storeAction] at sFields
          have rawRead : rawReport.consulted = none :=
            rFields.consulted.trans (by simp [originalPaperPhysicalMapSample, noRead])
          have storeRead : storeReport.consulted = none := sFields.consulted.trans noRead
          have rawCursor : rawNext.cursor = raw.cursor := rFields.cursor
          cases out : tick.reply with
          | none =>
            obtain ⟨heads, tape⟩ := paper_port_same_physical pair rFields sFields
              (by simp [originalPaperPreWorkLift, originalPaperStoreWorkLift, out])
              (by simp [originalPaperPreWorkLift, originalPaperStoreWorkLift, out])
            have rCtl : rawNext.work.header.control = .working tick.control := by
              simpa [originalPaperPreWorkLift, out] using rFields.control
            have sCtl : storeNext.work.header.control = .working tick.control command := by
              simpa [originalPaperStoreWorkLift, out] using sFields.control
            have rOrd : rawNext.work.header.ordinal = raw.work.header.ordinal := by
              simpa [originalPaperPreWorkLift, out] using rFields.ordinal
            have sOrd : storeNext.work.header.ordinal = store.work.header.ordinal := by
              simpa [originalPaperStoreWorkLift, out] using sFields.ordinal
            have sCursor : storeNext.cursor = store.cursor := by
              simpa [originalPaperStoreWorkLift, out] using sFields.cursor
            have sReply : storeReport.reply = none := by
              simpa [originalPaperStoreWorkLift, out] using sFields.reply
            refine ⟨⟨heads, tape, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp only [originalPaperPhysicalPortPhaseRelation, rCtl, sCtl]
              exact ⟨True.intro, by omega, by omega, by omega, (by rw [sOrd]; exact retained)⟩
            · simpa [rawRead] using rawCursor
            · rw [rawRead, storeRead]
              rfl
            · intro m before arrived
              omega
            · intro y printed
              cases (sReply.symm.trans printed)
          | some output =>
            obtain ⟨heads, tape⟩ := paper_port_same_physical pair rFields sFields
              (by simp [originalPaperPreWorkLift, originalPaperStoreWorkLift, out])
              (by simp [originalPaperPreWorkLift, originalPaperStoreWorkLift, out])
            have rCtl : rawNext.work.header.control = .inputReady tick.control := by
              simpa [originalPaperPreWorkLift, out] using rFields.control
            have sCtl : storeNext.work.header.control = .inputReady tick.control := by
              simpa [originalPaperStoreWorkLift, out] using sFields.control
            have rOrd : rawNext.work.header.ordinal = raw.work.header.ordinal + 1 := by
              simpa [originalPaperPreWorkLift, out] using rFields.ordinal
            have sOrd : storeNext.work.header.ordinal = store.work.header.ordinal + 1 := by
              simpa [originalPaperStoreWorkLift, out] using sFields.ordinal
            have sCursor : storeNext.cursor = store.cursor + 1 := by
              simpa [originalPaperStoreWorkLift, out] using sFields.cursor
            have sReply : storeReport.reply = some (originalVirtualStoreReportReply encode command output) := by
              simpa [originalPaperStoreWorkLift, out] using sFields.reply
            refine ⟨⟨heads, tape, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp only [originalPaperPhysicalPortPhaseRelation, rCtl, sCtl]
              exact ⟨True.intro, by omega, by omega, by omega⟩
            · simpa [rawRead] using rawCursor
            · rw [rawRead, storeRead]
              rfl
            · intro m before arrived
              omega
            · intro y printed
              refine ⟨command, output, ?_, ?_, ?_, (Option.some.inj (sReply.symm.trans printed)).symm⟩
              · rw [sFields.reportOrdinal]
                exact retained
              · rw [rFields.reportOrdinal, sFields.reportOrdinal]
                exact oldRaw
              · simpa [originalPaperPreWorkLift, out] using rFields.reply
      | inputReady qr =>
        cases hs : store.work.header.control with
        | boot qs =>
          simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phase
        | inputReady qs =>
          simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phase
          obtain ⟨same, oldRaw, inputRaw, inputStore⟩ := phase
          subst qs
          obtain ⟨command, retained, sampleEq⟩ :=
            paper_port_ready_has_intake program encode dummy source store xs b sm qr hs inputStore hsm
          let ac := originalPaperCompiledVirtualAction encode dummy command
          have rAction : paperPortSelectedAction (originalPaperPreDriver program) raw xs
              (originalPaperPhysicalMapSample encode dummy sm) =
                ⟨⟨.working (program.accept qr ac), xs, fun _ => .stay, none⟩, true⟩ := by
            unfold paperPortSelectedAction
            rw [hr, sampleEq]
            all_goals rfl
          have sAction : paperPortSelectedAction (originalPaperStorePreAdapter program encode dummy)
              store xs sm =
                ⟨⟨.working (program.accept qr ac) command, xs, fun _ => .stay, none⟩, false⟩ := by
            unfold paperPortSelectedAction
            rw [hs, sampleEq]
            all_goals rfl
          rw [rAction] at rFields
          rw [sAction] at sFields
          obtain ⟨heads, tape⟩ := paper_port_same_physical pair rFields sFields rfl rfl
          have rCtl : rawNext.work.header.control = .working (program.accept qr ac) := rFields.control
          have sCtl : storeNext.work.header.control = .working (program.accept qr ac) command := sFields.control
          have rOrd : rawNext.work.header.ordinal = raw.work.header.ordinal := rFields.ordinal
          have sOrd : storeNext.work.header.ordinal = store.work.header.ordinal := sFields.ordinal
          have rCursor : rawNext.cursor = raw.cursor + 1 := rFields.cursor
          have sCursor : storeNext.cursor = store.cursor := sFields.cursor
          have seenRaw : rawReport.consulted.isSome = true := by
            simp [rFields.consulted, sampleEq, originalPaperPhysicalMapSample]
          have seenStore : storeReport.consulted.isSome = true := by
            simp [sFields.consulted, sampleEq]
          refine ⟨⟨heads, tape, ?_⟩, ?_, seenRaw.trans seenStore.symm, ?_, ?_⟩
          · simp only [originalPaperPhysicalPortPhaseRelation, rCtl, sCtl]
            exact ⟨True.intro, by omega, by omega, by omega, (by rw [sOrd]; exact retained)⟩
          · simpa [seenRaw] using rCursor
          · intro m before arrived
            omega
          · intro y printed
            have noReply : storeReport.reply = none := sFields.reply
            cases (noReply.symm.trans printed)
        | working qs command =>
          simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phase

end TwoTapes.TrailingInput
