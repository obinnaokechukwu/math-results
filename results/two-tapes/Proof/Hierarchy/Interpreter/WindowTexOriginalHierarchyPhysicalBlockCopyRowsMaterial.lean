module
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A fixed width encoded work block has unary symbol marks at
its leftmost cell, terminated by a real zero or an untouched
blank. This fixed interpreter copy primitive transfers that
symbol to the destination block/counter and rewinds both
heads using the just authored counter and its own known
length, not a host integer in the controller. -/
def texHierarchyPhysicalBlockCopyTableMaterial (guide : Fin 2) :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 4) (Option Bool) :=
  fun st xs=>if st=0 then
    if xs 0=some true then ⟨0,fun i=>if i=0 then xs 0 else some true,fun _=>.right⟩
    else ⟨1,fun i=>if i=0 then xs 0 else some false,fun _=>.left⟩
  else if st=1 then
    if xs guide=some true then ⟨1,xs,fun _=>.left⟩
    else ⟨2,xs,fun _=>.right⟩
  else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalBlockCopyOneStepMaterial (guide : Fin 2)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0) (one : c.tape (0,c.heads 0)=some true):
    let out:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide) c
    out.state=0 ∧ out.heads 0=c.heads 0+1 ∧ out.heads 1=c.heads 1+1 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if z=c.heads 1 then some true else c.tape (1,z)) :=by
  intro out
  let xs:=texHierarchyOrdinaryScanMaterial c
  have row : texHierarchyPhysicalBlockCopyTableMaterial guide c.state xs=
      ⟨0,fun i=>if i=0 then xs 0 else some true,fun _=>.right⟩:=by
    simp [texHierarchyPhysicalBlockCopyTableMaterial,mode,xs,texHierarchyOrdinaryScanMaterial,one]
  have stepEq : out=⟨0,fun i=>c.heads i+1,fun z=>if z.2=c.heads z.1 then
      if z.1=0 then xs 0 else some true else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    change (let r:=texHierarchyPhysicalBlockCopyTableMaterial guide c.state xs
      ; ⟨r.state,fun i=>c.heads i+(r.move i).offset,
        fun z=>if z.2=c.heads z.1 then r.write z.1 else c.tape z⟩ :
        TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))=_
    rw [row]
    rfl
  rw [stepEq]
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro z
    by_cases atHead : z=c.heads 0 <;> simp [atHead,xs,texHierarchyOrdinaryScanMaterial]
  · intro z
    simp

theorem texHierarchyPhysicalBlockCopyPrefixMaterial (guide : Fin 2) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0)
    (ones : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide)) n c
    out.state=0 ∧ out.heads 0=c.heads 0+Int.ofNat n ∧ out.heads 1=c.heads 1+Int.ofNat n ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if c.heads 1≤z∧z<c.heads 1+Int.ofNat n then some true else c.tape (1,z)) :=by
  induction n generalizing c with
  | zero=>
    intro out
    refine ⟨mode,?_,?_,fun _=>rfl,?_⟩
    · simp [out,texHierarchyPrimitiveRunMaterial]
    · simp [out,texHierarchyPrimitiveRunMaterial]
    · intro z
      change c.tape (1,z)=(if c.heads 1≤z∧z<c.heads 1+Int.ofNat 0 then some true else c.tape (1,z))
      have outside : ¬(c.heads 1≤z∧z<c.heads 1+Int.ofNat 0):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero]
        omega
      rw [ite_eq_right outside]
  | succ n ih=>
    intro out
    have one : c.tape (0,c.heads 0)=some true:=by simpa using ones 0 (by omega)
    let c1:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide) c
    obtain ⟨mode1,head0,head1,source,counter⟩:=texHierarchyPhysicalBlockCopyOneStepMaterial guide c mode one
    have nextOnes : ∀ i<n,c1.tape (0,c1.heads 0+Int.ofNat i)=some true:=by
      intro i hi
      rw [source,head0]
      have addr : c.heads 0+1+Int.ofNat i=c.heads 0+Int.ofNat (i+1):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
        omega
      rw [addr]
      exact ones (i+1) (by omega)
    obtain ⟨done,final0,final1,finalSource,finalCounter⟩:=ih c1 mode1 nextOnes
    have same : out=texHierarchyPrimitiveRunMaterial
        (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide)) n c1:=rfl
    rw [same]
    refine ⟨done,?_,?_,?_,?_⟩
    · rw [final0,head0]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · rw [final1,head1]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · intro z
      exact (finalSource z).trans (source z)
    · intro z
      rw [finalCounter,head1]
      by_cases middle : c.heads 1+1≤z∧z<c.heads 1+1+Int.ofNat n
      · have inside : c.heads 1≤z∧z<c.heads 1+Int.ofNat (n+1):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at middle ⊢
          omega
        rw [ite_eq_left middle,ite_eq_left inside]
      · rw [ite_eq_right middle,counter]
        by_cases atFirst : z=c.heads 1
        · have inside : c.heads 1≤z∧z<c.heads 1+Int.ofNat (n+1):=by
            simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
            omega
          rw [ite_eq_left atFirst,ite_eq_left inside]
        · have outside : ¬(c.heads 1≤z∧z<c.heads 1+Int.ofNat (n+1)):=by
            simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at middle ⊢
            omega
          rw [ite_eq_right atFirst,ite_eq_right outside]

end TwoTapes.Physical.Preparation
