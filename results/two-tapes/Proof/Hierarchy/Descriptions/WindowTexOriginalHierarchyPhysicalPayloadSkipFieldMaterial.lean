module
public import WindowTexOriginalHierarchyPhysicalPayloadSkipRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalPayloadSkipMarksMaterial {p : Nat} (tableHead : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 7) (Option Bool))
    (live : c.state.val<5)
    (marks : ∀ j<n,c.tape (tableHead,c.heads tableHead+Int.ofNat j)=some true):
    let out:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead)) n c
    out.state=c.state ∧ out.heads tableHead=c.heads tableHead+Int.ofNat n ∧
    (∀ i,i≠tableHead → out.heads i=c.heads i) ∧ out.tape=c.tape :=by
  induction n generalizing c with
  | zero=>
    intro out
    exact ⟨rfl,(Int.add_zero _).symm,fun _ _=>rfl,rfl⟩
  | succ n ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead)) n c
    obtain ⟨mode,head,parked,echo⟩:=ih c live (fun j hj=>marks j (by omega))
    have mark : before.tape (tableHead,before.heads tableHead)=some true:=by rw [echo,head];exact marks n (by omega)
    have nextLive : before.state.val<5:=by rw [mode];exact live
    have paid:=texHierarchyPhysicalPayloadSkipMarkMaterial tableHead before nextLive mark
    have same : out=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead) before:=
      texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [same,paid]
    refine ⟨mode,?_,?_,echo⟩
    · change before.heads tableHead+((if tableHead=tableHead then .right else .stay):Motion).offset=c.heads tableHead+Int.ofNat (n+1)
      rw [ite_eq_left rfl]
      change before.heads tableHead+1=_
      rw [head]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · intro i other
      change before.heads i+((if i=tableHead then .right else .stay):Motion).offset=c.heads i
      rw [ite_eq_right other]
      change before.heads i+0=c.heads i
      rw [Int.add_zero,parked i other]

/-- Exactly n+1 actual read-only instructions consume a payload
field, including the delimiter which increments the finite field
count. The description head is at the next field, not at the
last bit of the old one. -/
theorem texHierarchyPhysicalPayloadSkipFieldMaterial {p : Nat} (tableHead : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 7) (Option Bool))
    (live : c.state.val<5)
    (marks : ∀ j<n,c.tape (tableHead,c.heads tableHead+Int.ofNat j)=some true)
    (delimiter : c.tape (tableHead,c.heads tableHead+Int.ofNat n)=some false):
    let out:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead)) (n+1) c
    out.state.val=c.state.val+1 ∧ out.heads tableHead=c.heads tableHead+Int.ofNat n+1 ∧
    (∀ i,i≠tableHead → out.heads i=c.heads i) ∧ out.tape=c.tape :=by
  intro out
  let before:=texHierarchyPrimitiveRunMaterial
    (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead)) n c
  obtain ⟨mode,head,parked,echo⟩:=texHierarchyPhysicalPayloadSkipMarksMaterial tableHead n c live marks
  have actualDelimiter : before.tape (tableHead,before.heads tableHead)=some false:=by
    rw [echo,head];exact delimiter
  have nextLive : before.state.val<5:=by rw [mode];exact live
  have paid:=texHierarchyPhysicalPayloadSkipDelimiterMaterial tableHead before nextLive actualDelimiter
  have same : out=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead) before:=
    texHierarchyPrimitiveRunLastStepMaterial _ n c
  rw [same,paid]
  refine ⟨?_,?_,?_,echo⟩
  · change before.state.val+1=c.state.val+1
    rw [mode]
  · change before.heads tableHead+((if tableHead=tableHead then .right else .stay):Motion).offset=c.heads tableHead+Int.ofNat n+1
    rw [ite_eq_left rfl]
    change before.heads tableHead+1=_
    rw [head]
  · intro i other
    change before.heads i+((if i=tableHead then .right else .stay):Motion).offset=c.heads i
    rw [ite_eq_right other]
    change before.heads i+0=c.heads i
    rw [Int.add_zero,parked i other]

end TwoTapes.Physical.Preparation
