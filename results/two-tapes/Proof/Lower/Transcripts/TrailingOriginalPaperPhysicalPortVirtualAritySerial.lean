module

public import TrailingOriginalPaperPhysicalPortVirtualArityStep
public import TrailingOriginalPaperPhysicalPortWorkBudget

@[expose] public section

/-! Literal chronological p-work projection for an arbitrary
number of stationary extra virtual tapes. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

def originalPaperProjectWideRawOutcome {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : OriginalPaperPhysicalRawState p (κ+extra) Q Sym Γ ×
      List (TrailingReport p (OriginalPaperParallelAction (κ+extra) Γ) (Fin (κ+extra) → Γ))) :
    OriginalPaperPhysicalRawState p κ Q Sym Γ ×
      List (TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ)) :=
  (originalPaperProjectWideRawState (extra := extra) wide.1,
    wide.2.map (originalPaperProjectWideRawRow (extra := extra)))

private theorem paper_arity_same_attempt
    {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ)
    (blank : Γ) (source : CommandSchedule (OriginalPaperParallelAction κ Γ))
    (raw : OriginalPaperPhysicalRawState p (κ+extra) Q Sym Γ) :
    trailingAttemptsCoin (originalPaperPreDriver wide)
      (originalPaperIdlePaddedSchedule blank source) raw =
    trailingAttemptsCoin (originalPaperPreDriver (originalPaperRestrictVirtualArity wide blank))
      source (originalPaperProjectWideRawState (extra := extra) raw) := by
  cases scan : scannedSymbols raw.work with
  | none => simp [trailingAttemptsCoin, originalPaperProjectWideRawState, scan]
  | some xs =>
      cases ctrl : raw.work.header.control with
      | working q =>
          cases ask : wide.asks q xs <;>
            simp [trailingAttemptsCoin, originalPaperPreDriver, originalPaperRestrictVirtualArity,
              originalPaperPortCoinRequest, originalPaperProjectWideRawState, scan, ctrl, ask]
      | inputReady q =>
          simp only [trailingAttemptsCoin, originalPaperProjectWideRawState, scan, originalPaperPreDriver, ctrl,
            originalPaperRestrictVirtualArity]
          cases checkedConsult (originalPaperIdlePaddedSchedule (extra := extra) blank source)
              raw.cursor raw.work.header.ordinal <;>
            cases checkedConsult source raw.cursor raw.work.header.ordinal <;> rfl

/-- On a literal padded virtual action word, the completed optional
first-cut simulation is the original wider trace with only its
virtual data projected. The entire p-work trace and timeouts agree. -/
theorem original_paper_restrict_virtual_arity_serial
    {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ)
    (blank : Γ) (source : CommandSchedule (OriginalPaperParallelAction κ Γ))
    (stream : Nat → Bool) (cut fuel offset : Nat)
    (raw : OriginalPaperPhysicalRawState p (κ+extra) Q Sym Γ) :
    (runTrailingSerialToReply (originalPaperPreDriver wide)
      (originalPaperIdlePaddedSchedule blank source) stream cut fuel offset raw).map
        (originalPaperProjectWideRawOutcome (extra := extra)) =
    runTrailingSerialToReply (originalPaperPreDriver (originalPaperRestrictVirtualArity wide blank))
      source stream cut fuel offset (originalPaperProjectWideRawState (extra := extra) raw) := by
  let W := originalPaperPreDriver wide
  let S := originalPaperPreDriver (originalPaperRestrictVirtualArity wide blank)
  let padded := originalPaperIdlePaddedSchedule (extra := extra) blank source
  let state := originalPaperProjectWideRawState (p := p) (κ := κ) (extra := extra) (Q := Q) (Sym := Sym) (Γ := Γ)
  let row := originalPaperProjectWideRawRow (p := p) (κ := κ) (extra := extra) (Γ := Γ)
  let outcome := originalPaperProjectWideRawOutcome
    (p := p) (κ := κ) (extra := extra) (Q := Q) (Sym := Sym) (Γ := Γ)
  change (runTrailingSerialToReply W padded stream cut fuel offset raw).map outcome =
    runTrailingSerialToReply S source stream cut fuel offset (state raw)
  induction fuel generalizing offset raw with
  | zero =>
      by_cases hit : raw.work.header.ordinal = cut <;>
        simp [runTrailingSerialToReply, originalPaperProjectWideRawState, state,
          originalPaperProjectWideRawOutcome, outcome, hit]
  | succ f ih =>
      by_cases hit : raw.work.header.ordinal = cut
      · simp [runTrailingSerialToReply, originalPaperProjectWideRawState, state,
          originalPaperProjectWideRawOutcome, outcome, hit]
      · by_cases earlier : raw.work.header.ordinal < cut
        · have tries : trailingAttemptsCoin W padded raw = trailingAttemptsCoin S source (state raw) :=
            paper_arity_same_attempt wide blank source raw
          have carry (b : Bool) (nextBit : Nat) :
              (match trailingStep W padded (fun _ _ => b) raw with
                | none => none
                | some (u, rr) => (runTrailingSerialToReply W padded stream cut f nextBit u).map
                    (fun res : OriginalPaperPhysicalRawState p (κ+extra) Q Sym Γ ×
                      List (TrailingReport p (OriginalPaperParallelAction (κ+extra) Γ) (Fin (κ+extra) → Γ)) =>
                      (res.1,rr :: res.2))).map outcome =
              match trailingStep S source (fun _ _ => b) (state raw) with
              | none => none
              | some (u, sr) => (runTrailingSerialToReply S source stream cut f nextBit u).map
                  (fun res : OriginalPaperPhysicalRawState p κ Q Sym Γ ×
                    List (TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ)) =>
                    (res.1,sr :: res.2)) := by
            have projected : (trailingStep W padded (fun _ _ => b) raw).map
                (fun res => (state res.1, row res.2)) =
              trailingStep S source (fun _ _ => b) (state raw) :=
              original_paper_restrict_virtual_arity_step wide blank source (fun _ _ => b) raw
            cases take : trailingStep W padded (fun _ _ => b) raw with
            | none =>
                have shortNone : trailingStep S source (fun _ _ => b) (state raw) = none :=
                  projected.symm.trans (congrArg
                    (fun z => z.map (fun res => (state res.1, row res.2))) take)
                rw [shortNone]
                rfl
            | some r =>
                obtain ⟨u,rr⟩ := r
                have shortSome : trailingStep S source (fun _ _ => b) (state raw) =
                    some (state u, row rr) :=
                  projected.symm.trans (congrArg
                    (fun z => z.map (fun res => (state res.1, row res.2))) take)
                rw [shortSome]
                change ((runTrailingSerialToReply W padded stream cut f nextBit u).map
                    (fun res : OriginalPaperPhysicalRawState p (κ+extra) Q Sym Γ ×
                      List (TrailingReport p (OriginalPaperParallelAction (κ+extra) Γ) (Fin (κ+extra) → Γ)) =>
                      (res.1,rr :: res.2))).map outcome =
                  (runTrailingSerialToReply S source stream cut f nextBit (state u)).map
                    (fun res : OriginalPaperPhysicalRawState p κ Q Sym Γ ×
                      List (TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ)) =>
                      (res.1,row rr :: res.2))
                rw [← ih nextBit u]
                cases runTrailingSerialToReply W padded stream cut f nextBit u with
                | none => rfl
                | some tail =>
                    obtain ⟨finish,rows⟩ := tail
                    rfl
          have hitSmall : (state raw).work.header.ordinal ≠ cut := hit
          have earlySmall : (state raw).work.header.ordinal < cut := earlier
          simp only [runTrailingSerialToReply, ite_eq_right hit, ite_eq_left earlier,
            ite_eq_right hitSmall, ite_eq_left earlySmall, ← tries]
          have actual := carry
            (if trailingAttemptsCoin W padded raw then stream offset else false)
            (if trailingAttemptsCoin W padded raw then offset+1 else offset)
          generalize wideStep : trailingStep W padded
            (fun _ _ => if trailingAttemptsCoin W padded raw then stream offset else false)
            raw = wideResult at actual ⊢
          generalize smallStep : trailingStep S source
            (fun _ _ => if trailingAttemptsCoin W padded raw then stream offset else false)
            (state raw) = smallResult at actual ⊢
          cases wideResult with
          | none =>
              cases smallResult with
              | none => exact actual
              | some v =>
                  obtain ⟨_,_⟩ := v
                  exact actual
          | some u =>
              obtain ⟨_,_⟩ := u
              cases smallResult with
              | none => exact actual
              | some v =>
                  obtain ⟨_,_⟩ := v
                  exact actual
        · have hitSmall : (state raw).work.header.ordinal ≠ cut := hit
          have notEarlySmall : ¬ (state raw).work.header.ordinal < cut := earlier
          simp only [runTrailingSerialToReply, ite_eq_right hit, ite_eq_right earlier,
            ite_eq_right hitSmall, ite_eq_right notEarlySmall, Option.map_none]

/-- The physical billed count is exactly invariant after projecting
the same complete chronological read/work report list. -/
theorem original_paper_restrict_virtual_arity_work_clock
    {p κ extra : Nat} {Γ : Type}
    (rows : List (TrailingReport p (OriginalPaperParallelAction (κ+extra) Γ) (Fin (κ+extra) → Γ))) :
    originalPaperPhysicalWorkClock (rows.map (originalPaperProjectWideRawRow (extra := extra))) =
      originalPaperPhysicalWorkClock rows := by
  induction rows with
  | nil => rfl
  | cons front rest ih =>
      have consult :
          (originalPaperProjectWideRawRow (extra := extra) front).consulted.isSome =
            front.consulted.isSome := Option.isSome_map
      simp only [List.map_cons, originalPaperPhysicalWorkClock, consult, ih]

end TwoTapes.TrailingInput
