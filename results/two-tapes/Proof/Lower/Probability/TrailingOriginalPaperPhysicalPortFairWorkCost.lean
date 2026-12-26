module

public import TrailingOriginalPaperPhysicalPortWorkBudget
public import TrailingOriginalPaperFairExactStationaryCharge
public import TrailingSerialPureFairTailExpectation

@[expose] public section

/-! Exact stationary-time displacement on the actual two physical
controllers. No external measure law is imported. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder FairPrefixMasks FairRationalCut

private theorem paper_port_option_timeout_iff {α : Type} {outcome : Option α} {P : Prop}
    (present : outcome.isSome = true ↔ P) : outcome.isNone = true ↔ ¬ P := by
  cases outcome with
  | none =>
      constructor
      · intro _ yes
        have impossible : false = true := present.mpr yes
        cases impossible
      · intro _
        rfl
  | some answer =>
      constructor
      · intro no
        have impossible : false = true := no
        cases impossible
      · intro absent
        have yes : P := present.mp rfl
        exact False.elim (absent yes)

/-- Exact fair timeout-tail equality: the m stationary intakes on
the actual store-side report clock contribute exactly m to its cut.
The raw work event is absence of any genuine first-cut completion
with at most the stated number of observed non-intake rows. -/
theorem original_paper_physical_port_fair_work_cost
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (start : ReplayState p Q Sym)
    (zero : start.header.ordinal = 0) (m offset : Nat) (positive : 0 < m) :
    let store := originalPaperPhysicalStoreStart (κ := κ) start
    cutSeries (fun j => rationalMaskOuterCost
      (pureSerialTimeoutEvent (originalPaperStorePreAdapter program encode dummy)
        source m offset store j)) =
      add (ofRat (m : Rat) Rat.natCast_nonneg)
        (cutSeries (fun j => rationalMaskOuterCost (fun stream =>
          ¬ OriginalPaperPhysicalWorkSuccess program encode dummy source stream start m offset j))) := by
  intro store
  apply original_paper_fair_exact_stationary_charge m
  · intro j early stream
    change (runTrailingSerialToReply (originalPaperStorePreAdapter program encode dummy)
      source stream m j offset store).isNone = true
    have absent : runTrailingSerialToReply (originalPaperStorePreAdapter program encode dummy)
        source stream m j offset store = none :=
      original_paper_physical_port_before_intakes_times_out program encode dummy source stream start zero
        m offset j positive early
    rw [absent]
    rfl
  · intro j stream
    change (runTrailingSerialToReply (originalPaperStorePreAdapter program encode dummy)
        source stream m (m+j) offset store).isNone = true ↔
      ¬ OriginalPaperPhysicalWorkSuccess program encode dummy source stream start m offset j
    exact paper_port_option_timeout_iff
      (original_paper_physical_port_exact_work_budget program encode dummy source stream start zero
        m offset j positive)

end TwoTapes.TrailingInput
