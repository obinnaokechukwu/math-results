module

public import DoubleCriticalV2.Cube.TargetCellLayout
import Lean.Elab.Tactic.Omega

/-! The actual layout has at least two added occurrences whenever
its reserved cells have fewer free directions than the ambient cube.
Use the width of the very same layout, not an arbitrary witness. -/

@[expose] public section
namespace DoubleCritical.V2.TargetLayout

open DoubleCritical.Cube

universe u v z
variable {n : ℕ} {T : Type z} {J : T→Type u} {L : T→Type v}
variable {B : ∀ t,J t→Finset (L t)} {targetBit : T→Option (Fin n)}
variable (D : TargetLayout B targetBit)

/-- Every actual box has a fixed coordinate: either inherited from its
reserved parent of width less than n, or from its leftover point. -/
theorem occurrence_box_has_fixed (hn : 0<n)
    (hwidth : ∀ t,(D.directions t).card<n) (a : D.Occurrence) :
    ∃ i b,D.box a i=some b := by
  classical
  rcases a with a|x
  · have hnot : ∃ i : Fin n,i∉D.directions a.1 := by
      by_contra h
      have hall : (Finset.univ : Finset (Fin n)) ⊆ D.directions a.1 := by
        intro i _
        by_contra hi
        exact h ⟨i,hi⟩
      have hc := Finset.card_le_card hall
      rw [Finset.card_univ,Fintype.card_fin] at hc
      have hl := hwidth a.1
      omega
    obtain ⟨i,hi⟩ := hnot
    have hfree : D.schedule.reservedCell a.1 i≠none :=
      fun h => hi ((D.schedule.reserved_free_iff a.1 i).mp h)
    cases hcell : D.schedule.reservedCell a.1 i with
    | none => exact (hfree hcell).elim
    | some b => exact ⟨i,b,D.box_parent_fixed (Sum.inl a) i b hcell⟩
  · let i : Fin n := ⟨0,hn⟩
    exact ⟨i,x.val i,rfl⟩

/-- Another genuine occurrence exists for every given occurrence:
a word disagreeing at the fixed coordinate is covered by the actual
layout, but cannot be covered by the given occurrence. -/
theorem occurrence_has_other (hn : 0<n)
    (hwidth : ∀ t,(D.directions t).card<n)
    (hJ : ∀ t,Nonempty (J t)) (a : D.Occurrence) :
    ∃ b : D.Occurrence,a≠b := by
  obtain ⟨i,v,hv⟩ := D.occurrence_box_has_fixed hn hwidth a
  let x : Word n := fun _ => !v
  obtain ⟨b,hb⟩ := D.active_occurrence_exists hJ x
  refine ⟨b,?_⟩
  intro he
  subst b
  have hbad : (!v)=v := hb i v hv
  cases v with
  | false => cases hbad
  | true => cases hbad

end DoubleCritical.V2.TargetLayout
