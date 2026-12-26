module

public import TrailingOriginalPaperPhysicalPortCouplingCore

@[expose] public section

/-! Literal common physical scan and paired sample acquisition. These
lemmas use the two real controllers on their actual original source. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

def originalPaperPhysicalMapSample {κ : Nat} {Γ : Type}
    (encode : Bool → Γ) (dummy : Γ) (sample : TrailingSample (StoreTuple κ)) :
    TrailingSample (OriginalPaperParallelAction κ Γ) :=
  ⟨sample.fresh.map (fun seen =>
    ⟨seen.position, originalPaperCompiledVirtualAction encode dummy seen.symbol⟩), sample.coin⟩

/-- Before the actual transition, both controllers acquire the same
optional chronological coin and the same literal input position.
The reference symbol alone is mapped to its compiled virtual action. -/
theorem original_paper_physical_port_same_sample
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ))
    {raw : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store : OriginalPaperPhysicalStoreState p κ Q Sym}
    (pair : OriginalPaperPhysicalPortLink source raw store) (xs : Fin p → Sym) (b : Bool) :
    collectTrailingSample (originalPaperPreDriver program)
        (originalPaperCompiledPreSource encode dummy source) (fun _ _ => b) raw xs =
      (collectTrailingSample (originalPaperStorePreAdapter program encode dummy)
        source (fun _ _ => b) store xs).map (originalPaperPhysicalMapSample encode dummy) := by
  have phases := pair.phase
  cases hr : raw.work.header.control with
  | working qr =>
    cases hs : store.work.header.control with
    | boot qs =>
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phases
      have heq := phases.1
      subst qs
      cases ha : program.asks qr xs <;>
        simp [collectTrailingSample, originalPaperPreDriver, originalPaperStorePreAdapter,
          originalPaperPortCoinRequest, originalPaperPhysicalMapSample, hr, hs, ha]
    | inputReady qs =>
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phases
    | working qs held =>
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phases
      have heq := phases.1
      subst qs
      cases ha : program.asks qr xs <;>
        simp [collectTrailingSample, originalPaperPreDriver, originalPaperStorePreAdapter,
          originalPaperPortCoinRequest, originalPaperPhysicalMapSample, hr, hs, ha]
  | inputReady qr =>
    cases hs : store.work.header.control with
    | boot qs =>
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phases
    | inputReady qs =>
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phases
      have ro := phases.2.1
      have rc := phases.2.2.1
      have sc := phases.2.2.2
      simp only [collectTrailingSample, originalPaperPreDriver, originalPaperStorePreAdapter,
        hr, hs]
      rw [rc, ro, sc, original_paper_physical_port_checked_consult]
      cases checkedConsult source store.work.header.ordinal store.work.header.ordinal <;> rfl
    | working qs held =>
      simp only [originalPaperPhysicalPortPhaseRelation, hr, hs] at phases

/-- A literal physical read miss or unauthorized/missing source read
aborts both actual transitions. If both scans and samples are present,
both actual transitions return a row. -/
theorem original_paper_physical_port_same_step_availability
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ))
    {raw : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store : OriginalPaperPhysicalStoreState p κ Q Sym}
    (pair : OriginalPaperPhysicalPortLink source raw store) (b : Bool) :
    (trailingStep (originalPaperPreDriver program)
      (originalPaperCompiledPreSource encode dummy source) (fun _ _ => b) raw).isSome =
    (trailingStep (originalPaperStorePreAdapter program encode dummy)
      source (fun _ _ => b) store).isSome := by
  have scans := original_paper_physical_port_same_scan pair
  cases hw : scannedSymbols store.work with
  | none =>
      have hwRaw : scannedSymbols raw.work = none := scans.trans hw
      simp [trailingStep, hwRaw, hw]
  | some xs =>
      have hwRaw : scannedSymbols raw.work = some xs := scans.trans hw
      have same := original_paper_physical_port_same_sample program encode dummy source pair xs b
      cases spent : collectTrailingSample (originalPaperStorePreAdapter program encode dummy)
          source (fun _ _ => b) store xs with
      | none =>
          have rawSpent : collectTrailingSample (originalPaperPreDriver program)
              (originalPaperCompiledPreSource encode dummy source)
              (fun _ _ => b) raw xs = none := by
            rw [same, spent]
            rfl
          simp [trailingStep, hwRaw, hw, rawSpent, spent]
      | some ss =>
          have rawSpent : collectTrailingSample (originalPaperPreDriver program)
              (originalPaperCompiledPreSource encode dummy source)
              (fun _ _ => b) raw xs =
                some (originalPaperPhysicalMapSample encode dummy ss) := by
            rw [same, spent]
            rfl
          simp [trailingStep, hwRaw, hw, rawSpent, spent]

end TwoTapes.TrailingInput
