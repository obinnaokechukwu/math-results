module
public import WindowTexOriginalHierarchyPhysicalUnaryHomeRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalUnaryHomeMarksMaterial {p : Nat} (i0 : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool))
    (mode : c.state=1) (marks : ∀ i<n,c.tape (i0,c.heads i0-Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0)) n c
    out.state=1 ∧ out.heads i0=c.heads i0-Int.ofNat n ∧
    (∀ i,i≠i0 → out.heads i=c.heads i) ∧ out.tape=c.tape :=by
  induction n generalizing c with
  | zero=>exact ⟨mode,(Int.sub_zero _).symm,fun _ _=>rfl,rfl⟩
  | succ n ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0)) n c
    obtain ⟨priorMode,h0,parked,echo⟩:=ih c mode (fun i hi=>marks i (by omega))
    have bit : before.tape (i0,before.heads i0)=some true:=by rw [echo,h0];exact marks n (by omega)
    have next:=texHierarchyPhysicalUnaryHomeMarkMaterial i0 before priorMode bit
    have actual : out=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0) before:=
      texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [actual,next]
    refine ⟨rfl,?_,?_,echo⟩
    · change before.heads i0+((if i0=i0 then .left else .stay):Motion).offset=c.heads i0-Int.ofNat (n+1)
      rw [ite_eq_left rfl]
      change before.heads i0+(-1)=_
      rw [h0]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · intro i other
      change before.heads i+((if i=i0 then .left else .stay):Motion).offset=c.heads i
      rw [ite_eq_right other]
      change before.heads i+0=_
      rw [Int.add_zero,parked i other]

/-- Actual reset of a unary head after n marked cells have been
traversed. Exactly n+2 physical steps restore the leftmost data
cell, including n=0. No cell is written or other head moved. -/
theorem texHierarchyPhysicalUnaryHomeMeasuredMaterial {p : Nat} (i0 : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool))
    (mode : c.state=0)
    (marks : ∀ i<n,c.tape (i0,c.heads i0-1-Int.ofNat i)=some true)
    (sentinel : c.tape (i0,c.heads i0-1-Int.ofNat n)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0)) (n+2) c
    out.state=2 ∧ out.heads i0=c.heads i0-Int.ofNat n ∧
    (∀ i,i≠i0 → out.heads i=c.heads i) ∧ out.tape=c.tape :=by
  intro out
  let step:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0)
  let start:=step c
  have launch : start=⟨1,fun i=>c.heads i+((if i=i0 then .left else .stay):Motion).offset,c.tape⟩:=
    texHierarchyPhysicalUnaryHomeLaunchMaterial i0 c mode
  have mode1 : start.state=1:=by rw [launch]
  have h0 : start.heads i0=c.heads i0-1:=by
    rw [launch]
    change c.heads i0+((if i0=i0 then .left else .stay):Motion).offset=_
    rw [ite_eq_left rfl]
    rfl
  have echo : start.tape=c.tape:=by rw [launch]
  have startParked : ∀ i,i≠i0 → start.heads i=c.heads i:=by
    intro i other
    rw [launch]
    change c.heads i+((if i=i0 then .left else .stay):Motion).offset=_
    rw [ite_eq_right other]
    exact Int.add_zero _
  have remaining : ∀ i<n,start.tape (i0,start.heads i0-Int.ofNat i)=some true:=by
    intro i hi
    rw [echo,h0]
    exact marks i hi
  let before:=texHierarchyPrimitiveRunMaterial step n start
  obtain ⟨beforeMode,head,parked,oldTape⟩:=texHierarchyPhysicalUnaryHomeMarksMaterial i0 n start mode1 remaining
  have atHome : before.tape (i0,before.heads i0)=none:=by rw [oldTape,head,h0,echo];exact sentinel
  have home:=texHierarchyPhysicalUnaryHomeReturnMaterial i0 before beforeMode atHome
  have route : out=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0) before:=by
    have count : n+2=(n+1)+1:=by omega
    unfold out
    rw [count]
    change texHierarchyPrimitiveRunMaterial step (n+1) start=step before
    exact texHierarchyPrimitiveRunLastStepMaterial step n start
  rw [route,home]
  refine ⟨rfl,?_,?_,oldTape.trans echo⟩
  · change before.heads i0+((if i0=i0 then .right else .stay):Motion).offset=c.heads i0-Int.ofNat n
    rw [ite_eq_left rfl]
    change before.heads i0+1=_
    rw [head,h0]
    omega
  · intro i other
    change before.heads i+((if i=i0 then .right else .stay):Motion).offset=c.heads i
    rw [ite_eq_right other]
    change before.heads i+0=_
    rw [Int.add_zero,parked i other,startParked i other]

end TwoTapes.Physical.Preparation
