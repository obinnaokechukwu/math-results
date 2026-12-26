module
public import WindowTexOriginalHierarchyPhysicalBinaryLengthRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalBinaryLengthPrefixMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 2) (Option Bool))
    (mode : c.state=0)
    (digits : ∀ i<n,∃ b,c.tape (0,c.heads 0+Int.ofNat i)=some b):
    let out:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial) n c
    out.state=0 ∧ out.heads 0=c.heads 0+Int.ofNat n ∧ out.heads 1=c.heads 1+Int.ofNat n ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if c.heads 1≤z∧z<c.heads 1+Int.ofNat n then some true else c.tape (1,z)) :=by
  induction n generalizing c with
  | zero=>
    intro out
    refine ⟨mode,(Int.add_zero _).symm,(Int.add_zero _).symm,fun _=>rfl,?_⟩
    intro z
    change c.tape (1,z)=(if c.heads 1≤z∧z<c.heads 1+Int.ofNat 0 then some true else c.tape (1,z))
    have outside : ¬(c.heads 1≤z∧z<c.heads 1+Int.ofNat 0):=by
      simp only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero]
      omega
    rw [ite_eq_right outside]
  | succ n ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial) n c
    obtain ⟨live,h0,h1,source,output⟩:=ih c mode (fun i hi=>digits i (by omega))
    obtain ⟨b,actual⟩:=digits n (by omega)
    have bit : before.tape (0,before.heads 0)=some b:=by rw [h0,source];exact actual
    obtain ⟨done,final0,final1,finalSource,finalOutput⟩:=texHierarchyPhysicalBinaryLengthBitStepMaterial before live b bit
    have same : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial before:=
      texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [same]
    refine ⟨done,?_,?_,?_,?_⟩
    · rw [final0,h0]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · rw [final1,h1]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · intro z
      exact (finalSource z).trans (source z)
    · intro z
      rw [finalOutput,h1]
      by_cases last : z=c.heads 1+Int.ofNat n
      · have inside : c.heads 1≤z∧z<c.heads 1+Int.ofNat (n+1):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at last ⊢
          omega
        rw [ite_eq_left last,ite_eq_left inside]
      · rw [ite_eq_right last,output]
        have sameRange : (c.heads 1≤z∧z<c.heads 1+Int.ofNat n)↔
            (c.heads 1≤z∧z<c.heads 1+Int.ofNat (n+1)):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at last ⊢
          omega
        by_cases inside : c.heads 1≤z∧z<c.heads 1+Int.ofNat n
        · rw [ite_eq_left inside,ite_eq_left (sameRange.mp inside)]
        · have outside : ¬(c.heads 1≤z∧z<c.heads 1+Int.ofNat (n+1)):=fun yes=>inside (sameRange.mpr yes)
          rw [ite_eq_right inside,ite_eq_right outside]

/-- Exactly n+1 physical instructions write a unary template
of the actual binary length n, including the actual blank-end
delimiter row. The binary input and all output cells outside
the new interval remain unchanged. -/
theorem texHierarchyPhysicalBinaryLengthMeasuredMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 2) (Option Bool))
    (mode : c.state=0) (digits : ∀ i<n,∃ b,c.tape (0,c.heads 0+Int.ofNat i)=some b)
    (blank : c.tape (0,c.heads 0+Int.ofNat n)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial) (n+1) c
    out.state=1 ∧ out.heads 0=c.heads 0+Int.ofNat n ∧ out.heads 1=c.heads 1+Int.ofNat n ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ i<n,out.tape (1,c.heads 1+Int.ofNat i)=some true) ∧ out.tape (1,c.heads 1+Int.ofNat n)=some false ∧
    (∀ z,z<c.heads 1∨c.heads 1+Int.ofNat n<z → out.tape (1,z)=c.tape (1,z)) :=by
  intro out
  let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial) n c
  obtain ⟨live,h0,h1,source,output⟩:=texHierarchyPhysicalBinaryLengthPrefixMaterial n c mode digits
  have endRead : before.tape (0,before.heads 0)=none:=by rw [h0,source];exact blank
  have row : texHierarchyPhysicalBinaryLengthTableMaterial before.state (texHierarchyOrdinaryScanMaterial before)=
      ⟨1,fun i=>if i=0 then texHierarchyOrdinaryScanMaterial before 0 else some false,fun _=>.stay⟩:=by
    rw [live]
    exact texHierarchyPhysicalBinaryLengthEndRowMaterial _ endRead
  obtain ⟨done,final0,final1,finalSource,finalOutput⟩:=texHierarchyOrdinaryCounterWriteStepMaterial
    texHierarchyPhysicalBinaryLengthTableMaterial before 1 (some false) _ row
  have actual : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial before:=
    texHierarchyPrimitiveRunLastStepMaterial _ n c
  rw [actual]
  refine ⟨done,(final0.trans (Int.add_zero _)).trans h0,(final1.trans (Int.add_zero _)).trans h1,?_,?_,?_,?_⟩
  · intro z
    exact (finalSource z).trans (source z)
  · intro i hi
    rw [finalOutput,h1]
    have notEnd : c.heads 1+Int.ofNat i≠c.heads 1+Int.ofNat n:=by
      simp only [Int.ofNat_eq_natCast]
      omega
    have inside : c.heads 1≤c.heads 1+Int.ofNat i∧c.heads 1+Int.ofNat i<c.heads 1+Int.ofNat n:=by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [ite_eq_right notEnd,output,ite_eq_left inside]
  · rw [finalOutput,h1,ite_eq_left rfl]
  · intro z outside
    rw [finalOutput,h1]
    have nonnegative : 0≤Int.ofNat n:=Int.natCast_nonneg n
    have notEnd : z≠c.heads 1+Int.ofNat n:=by rcases outside with h|h <;> omega
    have notInside : ¬(c.heads 1≤z∧z<c.heads 1+Int.ofNat n):=by rcases outside with h|h <;> omega
    rw [ite_eq_right notEnd,output,ite_eq_right notInside]

end TwoTapes.Physical.Preparation
