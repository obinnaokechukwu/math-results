module

public import TrailingOriginalPaperPhysicalPrePort

@[expose] public section

/-! Physical coupling foundation for the actual paper pre driver and
store adapter. The two row-local counters and latches are deliberately
not identified. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

abbrev OriginalPaperPhysicalRawState (p κ : Nat) (Q Sym Γ : Type) :=
  TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction κ Γ)

abbrev OriginalPaperPhysicalStoreState (p κ : Nat) (Q Sym : Type) :=
  TrailingState p (OriginalPaperStorePortPhase Q κ) Sym (StoreTuple κ)

/-- The working case retains the actual command at its unique old
input cursor; the raw cursor was already advanced at acceptance. -/
def originalPaperPhysicalPortPhaseRelation
    {p κ : Nat} {Q Sym Γ : Type} (source : CommandSchedule (StoreTuple κ))
    (raw : OriginalPaperPhysicalRawState p κ Q Sym Γ)
    (store : OriginalPaperPhysicalStoreState p κ Q Sym) : Prop :=
  let r := raw.work.header.ordinal
  let n := store.work.header.ordinal
  match raw.work.header.control, store.work.header.control with
  | .working q, .boot q' =>
      q = q' ∧ r = 0 ∧ n = 0 ∧ raw.cursor = 0 ∧ store.cursor = 0
  | .inputReady q, .inputReady q' =>
      q = q' ∧ r = n + 1 ∧ raw.cursor = n ∧ store.cursor = n
  | .working q, .working q' c =>
      q = q' ∧ r = n + 1 ∧ raw.cursor = n + 1 ∧ store.cursor = n ∧ source n = some c
  | _, _ => False

structure OriginalPaperPhysicalPortLink
    {p κ : Nat} {Q Sym Γ : Type} (source : CommandSchedule (StoreTuple κ))
    (raw : OriginalPaperPhysicalRawState p κ Q Sym Γ)
    (store : OriginalPaperPhysicalStoreState p κ Q Sym) : Prop where
  heads : raw.work.header.heads = store.work.header.heads
  tape : raw.work.tape = store.work.tape
  phase : originalPaperPhysicalPortPhaseRelation source raw store

/-- The actual lifted starts, with the original work tape and header. -/
theorem original_paper_physical_port_start_link
    {p κ : Nat} {Q Sym Γ : Type} (source : CommandSchedule (StoreTuple κ))
    (start : ReplayState p Q Sym) (zero : start.header.ordinal = 0) :
    OriginalPaperPhysicalPortLink source
      (trailingInitial (Cmd := OriginalPaperParallelAction κ Γ)
        (originalPaperPhysicalLift OriginalPaperPreDriverPhase.working start))
      (trailingInitial (Cmd := StoreTuple κ)
        (originalPaperPhysicalLift OriginalPaperStorePortPhase.boot start)) := by
  refine ⟨rfl, rfl, ?_⟩
  exact ⟨rfl, zero, zero, rfl, rfl⟩

/-- Both sides run the actual owner-dependent work scan, including the
same failure if a scanned cell is absent. No tuple is supplied. -/
theorem original_paper_physical_port_same_scan
    {p κ : Nat} {Q Sym Γ : Type} {source : CommandSchedule (StoreTuple κ)}
    {raw : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store : OriginalPaperPhysicalStoreState p κ Q Sym}
    (pair : OriginalPaperPhysicalPortLink source raw store) :
    scannedSymbols raw.work = scannedSymbols store.work := by
  have heads := pair.heads
  have tape := pair.tape
  cases raw with
  | mk wr cr lr =>
    cases store with
    | mk ws cs ls =>
      cases wr with
      | mk hr tr =>
        cases ws with
        | mk hs ts =>
          cases hr with
          | mk qr ar orr ir =>
            cases hs with
            | mk qs headsStore ordStore nextCoinStore =>
              change ar = headsStore at heads
              change tr = ts at tape
              cases heads
              cases tape
              rfl

/-- Both genuine checked consultation guards authorize this one
position. The fresh symbol is mapped but the recorded position is not. -/
theorem original_paper_physical_port_checked_consult
    {κ : Nat} {Γ : Type} (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (n : Nat) :
    checkedConsult (originalPaperCompiledPreSource encode dummy source) n (n + 1) =
      (checkedConsult source n n).map fun seen =>
        ⟨seen.position, originalPaperCompiledVirtualAction encode dummy seen.symbol⟩ := by
  simp only [checkedConsult, ite_eq_left (Nat.le_succ n), ite_eq_left (Nat.le_refl n),
    originalPaperCompiledPreSource]
  cases source n <;> rfl

/-- The cut tests of the actual chronological serial recursion align,
including at boot when the two output ordinals are both zero. -/
theorem original_paper_physical_port_cut_tests
    {p κ : Nat} {Q Sym Γ : Type} {source : CommandSchedule (StoreTuple κ)}
    {raw : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store : OriginalPaperPhysicalStoreState p κ Q Sym}
    (pair : OriginalPaperPhysicalPortLink source raw store) (m : Nat) (positive : 0 < m) :
    (raw.work.header.ordinal = m + 1 ↔ store.work.header.ordinal = m) ∧
      (raw.work.header.ordinal < m + 1 ↔ store.work.header.ordinal < m) := by
  have phases := pair.phase
  cases hr : raw.work.header.control with
  | working q =>
    cases hs : store.work.header.control with
    | boot q' =>
      have phase := phases
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phase
      have hraw := phase.2.1
      have hstore := phase.2.2.1
      omega
    | inputReady q' =>
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phases
    | working q' c =>
      have phase := phases
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phase
      have shifted := phase.2.1
      omega
  | inputReady q =>
    cases hs : store.work.header.control with
    | boot q' =>
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phases
    | inputReady q' =>
      have phase := phases
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phase
      have shifted := phase.2.1
      omega
    | working q' c =>
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phases

end TwoTapes.TrailingInput
