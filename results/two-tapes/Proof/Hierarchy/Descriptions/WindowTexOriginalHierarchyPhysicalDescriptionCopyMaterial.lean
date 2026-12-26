module
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A fixed three-tape physical bounded description copier.
Tape 0 is the original input, tape 1 the actual unary length,
tape 2 the copied description. A missing input bit before the
counter finishes is a real reject state. The real delimiter
row writes a blank after the copied description and the
counter then returns it and its own head to their origins. -/
def texHierarchyPhysicalDescriptionCopyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 3 (Fin 4) (Option Bool) :=
  fun st xs=>
    if st=0 then
      if xs 1=some true then
        match xs 0 with
        | none=>⟨3,xs,fun _=>.stay⟩
        | some b=>⟨0,fun i=>if i=2 then some b else xs i,fun _=>.right⟩
      else ⟨1,fun i=>if i=2 then none else xs i,fun i=>if i=0 then .stay else .left⟩
    else if st=1 then
      if xs 1=some true then ⟨1,xs,fun i=>if i=0 then .stay else .left⟩
      else ⟨2,xs,fun i=>if i=0 then .stay else .right⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalDescriptionCopyOneMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 4) (Option Bool))
    (mode : c.state=0) (b : Bool) (read : c.tape (0,c.heads 0)=some b)
    (mark : c.tape (1,c.heads 1)=some true):
    let out:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionCopyTableMaterial c
    out.state=0 ∧ (∀ i,out.heads i=c.heads i+1) ∧
    (∀ i,i≠2 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ z,out.tape (2,z)=if z=c.heads 2 then some b else c.tape (2,z)) :=by
  intro out
  let xs:=texHierarchyOrdinaryScanMaterial c
  have row : texHierarchyPhysicalDescriptionCopyTableMaterial c.state xs=
      ⟨0,fun i=>if i=2 then some b else xs i,fun _=>.right⟩:=by
    simp [texHierarchyPhysicalDescriptionCopyTableMaterial,mode,xs,texHierarchyOrdinaryScanMaterial,read,mark]
  have physical : out=⟨0,fun i=>c.heads i+1,fun z=>if z.2=c.heads z.1 then
      if z.1=2 then some b else xs z.1 else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    change (let r:=texHierarchyPhysicalDescriptionCopyTableMaterial c.state xs
      ; ⟨r.state,fun i=>c.heads i+(r.move i).offset,
        fun z=>if z.2=c.heads z.1 then r.write z.1 else c.tape z⟩ :
        TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 4) (Option Bool))=_
    rw [row]
    rfl
  rw [physical]
  refine ⟨rfl,fun _=>rfl,?_,?_⟩
  · intro i hi z
    by_cases here : z=c.heads i <;> simp [here,hi,xs,texHierarchyOrdinaryScanMaterial]
  · intro z;simp

/-- Every actual copied bit occupies its own physical cell,
with source and ruler read-only and all other output cells
untouched. The real loop sees only the unary length marks. -/
theorem texHierarchyPhysicalDescriptionCopyPrefixMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 4) (Option Bool)) (mode : c.state=0)
    (bits : ∀ i<n,∃ b,c.tape (0,c.heads 0+Int.ofNat i)=some b)
    (marks : ∀ i<n,c.tape (1,c.heads 1+Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionCopyTableMaterial) n c
    out.state=0 ∧ (∀ i,out.heads i=c.heads i+Int.ofNat n) ∧
    (∀ i,i≠2 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ i<n,out.tape (2,c.heads 2+Int.ofNat i)=c.tape (0,c.heads 0+Int.ofNat i)) ∧
    (∀ z,z<c.heads 2∨c.heads 2+Int.ofNat n≤z → out.tape (2,z)=c.tape (2,z)) :=by
  induction n generalizing c with
  | zero=>
    intro out
    refine ⟨mode,fun _=>(Int.add_zero _).symm,fun _ _ _=>rfl,?_,fun _ _=>rfl⟩
    intro i hi;exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih=>
    intro out
    let T:=texHierarchyPhysicalDescriptionCopyTableMaterial
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
    obtain ⟨q,heads,echo,copied,exterior⟩:=ih c mode (fun i hi=>bits i (by omega)) (fun i hi=>marks i (by omega))
    obtain ⟨b,sourceBit⟩:=bits n (by omega)
    have oldInput : before.tape (0,before.heads 0)=some b:=by
      have h : before.heads 0=c.heads 0+Int.ofNat n:=heads 0
      rw [h,echo 0 (by decide)]
      exact sourceBit
    have oldMark : before.tape (1,before.heads 1)=some true:=by
      have h : before.heads 1=c.heads 1+Int.ofNat n:=heads 1
      rw [h,echo 1 (by decide)]
      exact marks n (by omega)
    obtain ⟨done,stepHeads,stepEcho,stepWrite⟩:=texHierarchyPhysicalDescriptionCopyOneMaterial before q b oldInput oldMark
    have actual : out=texHierarchyOrdinaryStepMaterial T before:=texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [actual]
    refine ⟨done,?_,?_,?_,?_⟩
    · intro i
      rw [stepHeads,heads]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one,Int.add_assoc]
    · intro i hi z
      exact (stepEcho i hi z).trans (echo i hi z)
    · intro i hi
      rw [stepWrite,heads]
      by_cases same : i=n
      · subst i;rw [ite_eq_left rfl];exact sourceBit.symm
      · have earlier : i<n:=by omega
        have apart : c.heads 2+Int.ofNat i≠c.heads 2+Int.ofNat n:=by simp only [Int.ofNat_eq_natCast];omega
        rw [ite_eq_right apart]
        exact copied i earlier
    · intro z hz
      rw [stepWrite,heads]
      have neq : z≠c.heads 2+Int.ofNat n:=by simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at *;omega
      have outRange : z<c.heads 2∨c.heads 2+Int.ofNat n≤z:=by simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at *;omega
      rw [ite_eq_right neq]
      exact exterior z outRange

end TwoTapes.Physical.Preparation
