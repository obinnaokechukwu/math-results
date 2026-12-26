module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Read-only physical unary delimiter seek. Every actual one
produces one real right head move; the first zero delimiter
produces the stationary done row. All unrelated heads and
physical tape cells remain unchanged. -/
def texHierarchyPhysicalUnarySeekEndTableMaterial {p : Nat} (head : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 3) (Option Bool):=
  fun st xs=>
    if st=0 then
      match xs head with
      | some true=>⟨0,xs,fun i=>if i=head then .right else .stay⟩
      | some false=>⟨1,xs,fun _=>.stay⟩
      | none=>⟨2,xs,fun _=>.stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalUnarySeekEndMarkMaterial {p : Nat} (head : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool))
    (mode : c.state=0) (mark : c.tape (head,c.heads head)=some true):
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnarySeekEndTableMaterial head) c=
      ⟨0,fun i=>c.heads i+((if i=head then .right else .stay):Motion).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  simp [texHierarchyPhysicalUnarySeekEndTableMaterial,texHierarchyOrdinaryScanMaterial,mark]

theorem texHierarchyPhysicalUnarySeekEndPrefixMaterial {p : Nat} (head : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool))
    (mode : c.state=0) (marks : ∀ j<n,c.tape (head,c.heads head+Int.ofNat j)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnarySeekEndTableMaterial head)) n c
    out.state=0 ∧ out.heads head=c.heads head+Int.ofNat n ∧
    (∀ i,i≠head → out.heads i=c.heads i) ∧ out.tape=c.tape :=by
  induction n generalizing c with
  | zero=>exact ⟨mode,(Int.add_zero _).symm,fun _ _=>rfl,rfl⟩
  | succ n ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnarySeekEndTableMaterial head)) n c
    obtain ⟨live,h,parked,echo⟩:=ih c mode (fun j hj=>marks j (by omega))
    have mark : before.tape (head,before.heads head)=some true:=by rw [h,echo];exact marks n (by omega)
    have next:=texHierarchyPhysicalUnarySeekEndMarkMaterial head before live mark
    have reached : out=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnarySeekEndTableMaterial head) before:=
      texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [reached,next]
    refine ⟨rfl,?_,?_,echo⟩
    · change before.heads head+((if head=head then .right else .stay):Motion).offset=c.heads head+Int.ofNat (n+1)
      rw [ite_eq_left rfl]
      change before.heads head+1=_
      rw [h]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · intro i other
      change before.heads i+((if i=head then .right else .stay):Motion).offset=c.heads i
      rw [ite_eq_right other]
      change before.heads i+0=_
      rw [Int.add_zero,parked i other]

theorem texHierarchyPhysicalUnarySeekEndMeasuredMaterial {p : Nat} (head : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool))
    (mode : c.state=0)
    (marks : ∀ j<n,c.tape (head,c.heads head+Int.ofNat j)=some true)
    (delimiter : c.tape (head,c.heads head+Int.ofNat n)=some false):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnarySeekEndTableMaterial head)) (n+1) c
    out.state=1 ∧ out.heads head=c.heads head+Int.ofNat n ∧
    (∀ i,i≠head → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<n+1,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnarySeekEndTableMaterial head)) t c).state=0) :=by
  intro out
  let before:=texHierarchyPrimitiveRunMaterial
    (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnarySeekEndTableMaterial head)) n c
  obtain ⟨live,h,parked,echo⟩:=texHierarchyPhysicalUnarySeekEndPrefixMaterial head n c mode marks
  have read : before.tape (head,before.heads head)=some false:=by rw [h,echo];exact delimiter
  have row : texHierarchyPhysicalUnarySeekEndTableMaterial head before.state (texHierarchyOrdinaryScanMaterial before)=
      ⟨1,texHierarchyOrdinaryScanMaterial before,fun _=>.stay⟩:=by
    rw [live]
    simp [texHierarchyPhysicalUnarySeekEndTableMaterial,texHierarchyOrdinaryScanMaterial,read]
  have endStep:=texHierarchyOrdinaryEchoMoveStepMaterial
    (texHierarchyPhysicalUnarySeekEndTableMaterial head) before 1 _ row
  have reached : out=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnarySeekEndTableMaterial head) before:=
    texHierarchyPrimitiveRunLastStepMaterial _ n c
  rw [reached,endStep]
  refine ⟨rfl,?_,?_,echo,?_⟩
  · change before.heads head+0=c.heads head+Int.ofNat n
    rw [Int.add_zero,h]
  · intro i other
    change before.heads i+0=c.heads i
    rw [Int.add_zero,parked i other]
  · intro t ht
    exact (texHierarchyPhysicalUnarySeekEndPrefixMaterial head t c mode (fun j hj=>marks j (by omega))).1

end TwoTapes.Physical.Preparation
