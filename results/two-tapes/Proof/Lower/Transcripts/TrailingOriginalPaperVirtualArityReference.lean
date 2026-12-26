module

public import TrailingOriginalPaperPhysicalPortVirtualArity

@[expose] public section

/-! Actual reference virtual tapes for the manuscript's fixed
padding. Each tape operation stays in its own virtual coordinate. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

def originalPaperProjectWideVirtualState {κ extra : Nat} {Γ : Type}
    (s : ReplayState (κ+extra) Unit Γ) : ReplayState κ Unit Γ :=
  ⟨⟨s.header.control, (fun i => s.header.heads (Fin.castAdd extra i)),
      s.header.ordinal, s.header.nextCoin⟩,
    fun c => s.tape (Fin.castAdd extra c.1, c.2)⟩

def OriginalPaperExtraVirtualBlank {κ extra : Nat} {Γ : Type}
    (blank : Γ) (s : ReplayState (κ+extra) Unit Γ) : Prop :=
  ∀ i : Fin extra, s.header.heads (Fin.natAdd κ i) = 0 ∧
    ∀ j : Int, s.tape (Fin.natAdd κ i,j) = some blank

def originalPaperWidenStoreSchedule {κ extra : Nat}
    (source : CommandSchedule (StoreTuple κ)) : CommandSchedule (StoreTuple (κ+extra)) :=
  fun i => (source i).map (originalPaperWidenStoreTuple (extra := extra))

theorem original_paper_wide_virtual_blank_projects {κ extra : Nat} {Γ : Type} (blank : Γ) :
    originalPaperProjectWideVirtualState (extra := extra)
      (originalVirtualStoreBlank (κ := κ+extra) blank) =
      originalVirtualStoreBlank (κ := κ) blank := by
  rfl

theorem original_paper_wide_virtual_starts_extra_blank {κ extra : Nat} {Γ : Type} (blank : Γ) :
    OriginalPaperExtraVirtualBlank (κ := κ) (extra := extra) blank
      (originalVirtualStoreBlank (κ := κ+extra) blank) := by
  intro i
  exact ⟨rfl, fun _ => rfl⟩

/-- Complete scans restrict at the genuine first κ heads. It is not
valid merely to project a missing wide scan; the true tape is total. -/
theorem original_paper_wide_virtual_scan_projects {κ extra : Nat} {Γ : Type}
    (wide : ReplayState (κ+extra) Unit Γ) (total : ∀ c, (wide.tape c).isSome) :
    (scannedSymbols wide).map (originalPaperProjectWideReport (extra := extra)) =
      scannedSymbols (originalPaperProjectWideVirtualState (extra := extra) wide) := by
  have presentWide (i : Fin (κ+extra)) :
      (wide.tape (i,wide.header.heads i)).isSome := total _
  have presentSmall (i : Fin κ) :
      ((originalPaperProjectWideVirtualState (extra := extra) wide).tape
        (i,(originalPaperProjectWideVirtualState (extra := extra) wide).header.heads i)).isSome :=
    total _
  unfold scannedSymbols
  rw [dite_eq_left presentWide, dite_eq_left presentSmall]
  rfl

/-- The actual wider reference transition restricted to the first
κ tapes equals the real smaller tape transition, with actual optional
Unit reply. No simulator output participates in the chosen actions. -/
theorem original_paper_wide_virtual_advance_projects {κ extra : Nat} {Γ : Type}
    (encode : Bool → Γ) (blank : Γ) (sourceCmd : StoreTuple κ)
    (wide : ReplayState (κ+extra) Unit Γ) (coins : CoinTable)
    (wideRead : Fin (κ+extra) → Γ) (smallRead : Fin κ → Γ) :
    let wideNext := advance (originalVirtualStoreMachine encode blank) coins wide
      (originalPaperWidenStoreTuple (extra := extra) sourceCmd) wideRead
    (originalPaperProjectWideVirtualState (extra := extra) wideNext.1, wideNext.2) =
      advance (originalVirtualStoreMachine encode blank) coins
        (originalPaperProjectWideVirtualState (extra := extra) wide) sourceCmd smallRead := by
  simp [advance, originalVirtualStoreMachine, originalPaperProjectWideVirtualState,
    originalPaperWidenStoreTuple]

/-- Both the genuine extra blank frame and tape totality survive
one physically correct padded virtual reference action. -/
theorem original_paper_wide_virtual_advance_extra_blank {κ extra : Nat} {Γ : Type}
    (encode : Bool → Γ) (blank : Γ) (sourceCmd : StoreTuple κ)
    (wide : ReplayState (κ+extra) Unit Γ) (coins : CoinTable) (wideRead : Fin (κ+extra) → Γ)
    (old : OriginalPaperExtraVirtualBlank (κ := κ) (extra := extra) blank wide)
    (total : ∀ c, (wide.tape c).isSome) :
    let next := (advance (originalVirtualStoreMachine encode blank) coins wide
      (originalPaperWidenStoreTuple (extra := extra) sourceCmd) wideRead).1
    OriginalPaperExtraVirtualBlank (κ := κ) (extra := extra) blank next ∧
      (∀ c, (next.tape c).isSome) := by
  intro next
  constructor
  · intro i
    have earlier := old i
    constructor
    · simp [next, advance, originalVirtualStoreMachine, originalPaperWidenStoreTuple,
        originalVirtualStoreMotion, Motion.offset, earlier.1]
    · intro j
      have prev := earlier.2 j
      simp [next, advance, originalVirtualStoreMachine, originalPaperWidenStoreTuple,
        originalVirtualStoreWrite, prev]
  · intro c
    change (if c.2 = wide.header.heads c.1 then
      some (originalVirtualStoreWrite encode blank
        (originalPaperWidenStoreTuple (extra := extra) sourceCmd c.1))
      else wide.tape c).isSome
    split
    · rfl
    · exact total c

end TwoTapes.TrailingInput
