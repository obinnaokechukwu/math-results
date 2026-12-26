module
public import WindowTexOriginalHierarchyPhysicalUnaryHomeMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Actual unary home reset has no terminal before its final
paid blank-sentinel bounce; every strict prefix is still
initial or in the real read-only return sweep. -/
theorem texHierarchyPhysicalUnaryHomeFirstMaterial {p : Nat} (i0 : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool))
    (mode : c.state=0)
    (marks : ∀ i<n,c.tape (i0,c.heads i0-1-Int.ofNat i)=some true)
    (t : Nat) (before : t<n+2):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0)) t c
    out.state=0∨out.state=1 :=by
  cases t with
  | zero=>exact Or.inl mode
  | succ t=>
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
    have remaining : ∀ i<t,start.tape (i0,start.heads i0-Int.ofNat i)=some true:=by
      intro i hi
      rw [echo,h0]
      exact marks i (by omega)
    have priorRun:=texHierarchyPhysicalUnaryHomeMarksMaterial i0 t start mode1 remaining
    exact Or.inr priorRun.1

end TwoTapes.Physical.Preparation
