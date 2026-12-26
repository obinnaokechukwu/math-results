module
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderRowsMaterial
public import WindowTexOriginalHierarchyPrimitiveClockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Concatenation of two paid primitive prefixes of the same
actual deterministic table. -/
theorem texHierarchyPrimitiveRunAppendMaterial {X : Type} (step : X→X) (m n : Nat) (c : X):
    texHierarchyPrimitiveRunMaterial step (m+n) c=
      texHierarchyPrimitiveRunMaterial step n (texHierarchyPrimitiveRunMaterial step m c) :=by
  induction m generalizing c with
  | zero=>simp only [Nat.zero_add,texHierarchyPrimitiveRunMaterial]
  | succ m ih=>
    rw [Nat.succ_add]
    exact ih (step c)

/-- Actual n paid physical one-strokes over the unary header. The
counter tape after these strokes has exactly the n newly written
marks on its traversed segment; every other counter cell and every
description cell holds its original word. -/
theorem texHierarchyPhysicalUnaryHeaderPrefixMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 3) (Option Bool))
    (mode : c.state=0)
    (ones : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial) n c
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
    let c1:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial c
    obtain ⟨mode1,head0,head1,source,counter⟩:=texHierarchyPhysicalUnaryHeaderOneStepMaterial c mode one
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
        (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial) n c1:=rfl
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

/-- Measured physical unary description-field reader. Exactly n+1
primitive ticks copy the n input ones to physical unary counter
marks and author the real final zero delimiter. The source copy is
untouched everywhere; the two actual heads end at the first
following description symbol and the new counter delimiter. Counter
cells outside its authored interval remain untouched. -/
theorem texHierarchyPhysicalUnaryHeaderMeasuredMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 3) (Option Bool))
    (mode : c.state=0)
    (ones : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (delimiter : c.tape (0,c.heads 0+Int.ofNat n)=some false):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial) (n+1) c
    out.state=1 ∧ out.heads 0=c.heads 0+Int.ofNat (n+1) ∧ out.heads 1=c.heads 1+Int.ofNat n ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ i<n,out.tape (1,c.heads 1+Int.ofNat i)=some true) ∧
    out.tape (1,c.heads 1+Int.ofNat n)=some false ∧
    (∀ z,z<c.heads 1∨c.heads 1+Int.ofNat n<z→out.tape (1,z)=c.tape (1,z)) :=by
  intro out
  let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial) n c
  obtain ⟨mode1,head0,head1,source,counter⟩:=texHierarchyPhysicalUnaryHeaderPrefixMaterial n c mode ones
  have endRead : before.tape (0,before.heads 0)=some false:=by rw [head0,source];exact delimiter
  obtain ⟨done,final0,final1,finalSource,finalCounter⟩:=texHierarchyPhysicalUnaryHeaderDelimiterStepMaterial before mode1 endRead
  have same : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial before:=
    texHierarchyPrimitiveRunAppendMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial) n 1 c
  rw [same]
  refine ⟨done,?_,?_,?_,?_,?_,?_⟩
  · rw [final0,head0]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
    omega
  · rw [final1,head1]
  · intro z
    exact (finalSource z).trans (source z)
  · intro i hi
    rw [finalCounter,head1]
    have notEnd : c.heads 1+Int.ofNat i≠c.heads 1+Int.ofNat n:=by
      simp only [Int.ofNat_eq_natCast]
      omega
    have inside : c.heads 1≤c.heads 1+Int.ofNat i∧c.heads 1+Int.ofNat i<c.heads 1+Int.ofNat n:=by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [ite_eq_right notEnd,counter,ite_eq_left inside]
  · rw [finalCounter,head1,ite_eq_left rfl]
  · intro z outside
    rw [finalCounter,head1]
    have notEnd : z≠c.heads 1+Int.ofNat n:=by
      simp only [Int.ofNat_eq_natCast] at outside ⊢
      omega
    have notInside : ¬(c.heads 1≤z∧z<c.heads 1+Int.ofNat n):=by omega
    rw [ite_eq_right notEnd,counter,ite_eq_right notInside]

end TwoTapes.Physical.Preparation
