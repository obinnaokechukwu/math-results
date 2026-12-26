module
public import WindowTexOriginalHierarchyPhysicalFieldRewindRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A measured read-only traversal of exactly n actual scratch
ones in the reverse direction, while the description head is
parked and the comparison bit remains physically in control. -/
theorem texHierarchyPhysicalFieldRewindMarksMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Bool×Fin 4) (Option Bool))
    (b : Bool) (mode : c.state=(b,1))
    (marks : ∀ i<n,c.tape (1,c.heads 1-Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial) n c
    out.state=(b,1) ∧ out.heads 0=c.heads 0 ∧
    out.heads 1=c.heads 1-Int.ofNat n ∧ out.tape=c.tape :=by
  induction n generalizing c with
  | zero=>
    intro out
    exact ⟨mode,rfl,(Int.sub_zero _).symm,rfl⟩
  | succ n ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial) n c
    obtain ⟨priorMode,h0,h1,echo⟩:=ih c mode (fun i hi=>marks i (by omega))
    have lastMark : before.tape (1,before.heads 1)=some true:=by rw [echo,h1];exact marks n (by omega)
    have paid:=texHierarchyPhysicalFieldRewindMarkMaterial before b priorMode lastMark
    have reached : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial before:=
      texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [reached,paid]
    refine ⟨rfl,?_,?_,echo⟩
    · change before.heads 0+0=c.heads 0
      rw [Int.add_zero,h0]
    · change before.heads 1+(-1)=c.heads 1-Int.ofNat (n+1)
      rw [h1]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega

/-- From actual two delimiters, n+2 primitive read-only instructions
advance the table to its next field and restore the scratch key
head to its first cell (even for a zero-length key). All tape
addresses are unchanged and the actual verdict is retained. -/
theorem texHierarchyPhysicalFieldRewindMeasuredMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Bool×Fin 4) (Option Bool))
    (b : Bool) (mode : c.state=(b,0))
    (tableEnd : c.tape (0,c.heads 0)=some false)
    (keyEnd : c.tape (1,c.heads 1)=some false)
    (marks : ∀ i<n,c.tape (1,c.heads 1-1-Int.ofNat i)=some true)
    (sentinel : c.tape (1,c.heads 1-1-Int.ofNat n)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial) (n+2) c
    out.state=(b,2) ∧ out.heads 0=c.heads 0+1 ∧
    out.heads 1=c.heads 1-Int.ofNat n ∧ out.tape=c.tape :=by
  intro out
  let step:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial
  let start:=step c
  have launch : start=⟨(b,1),fun i=>c.heads i+((if i=0 then .right else .left):Motion).offset,c.tape⟩:=
    texHierarchyPhysicalFieldRewindLaunchMaterial c b mode tableEnd keyEnd
  have h0 : start.heads 0=c.heads 0+1:=congrArg (fun x=>x.heads 0) launch
  have h1 : start.heads 1=c.heads 1-1:=by
    have physical : start.heads 1=c.heads 1+(-1):=congrArg (fun x=>x.heads 1) launch
    rw [physical]
    omega
  have echo : start.tape=c.tape:=by rw [launch]
  have startMode : start.state=(b,1):=congrArg TexHierarchyOrdinaryConfigurationMaterial.state launch
  have leftMarks : ∀ i<n,start.tape (1,start.heads 1-Int.ofNat i)=some true:=by
    intro i hi
    rw [echo,h1]
    exact marks i hi
  let before:=texHierarchyPrimitiveRunMaterial step n start
  obtain ⟨beforeMode,f0,f1,oldTape⟩:=texHierarchyPhysicalFieldRewindMarksMaterial n start b startMode leftMarks
  have actualSentinel : before.tape (1,before.heads 1)=none:=by
    rw [oldTape,f1,echo,h1]
    exact sentinel
  have done:=texHierarchyPhysicalFieldRewindHomeMaterial before b beforeMode actualSentinel
  have route : out=step before:=by
    have sum : n+2=(n+1)+1:=by omega
    unfold out
    rw [sum]
    change texHierarchyPrimitiveRunMaterial step (n+1) start=step before
    exact texHierarchyPrimitiveRunLastStepMaterial step n start
  rw [route]
  change (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial before).state=(b,2) ∧
    (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial before).heads 0=c.heads 0+1 ∧
    (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial before).heads 1=c.heads 1-Int.ofNat n ∧
    (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial before).tape=c.tape
  rw [done]
  refine ⟨rfl,?_,?_,oldTape.trans echo⟩
  · change before.heads 0+0=c.heads 0+1
    rw [Int.add_zero,f0,h0]
  · change before.heads 1+1=c.heads 1-Int.ofNat n
    rw [f1,h1]
    omega

end TwoTapes.Physical.Preparation
