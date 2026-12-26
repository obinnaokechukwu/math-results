module
public import WindowTexOriginalHierarchyPhysicalBinaryCounterRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalBinaryCarryStepMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=1) (one : c.tape (1,c.heads 1)=some true):
    let out:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial c
    out.state=1 ∧ out.heads 0=c.heads 0 ∧ out.heads 1=c.heads 1+1 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if z=c.heads 1 then some false else c.tape (1,z)) :=by
  intro out
  have row : texHierarchyPhysicalBinaryCounterTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨1,fun i=>if i=0 then texHierarchyOrdinaryScanMaterial c 0 else some false,
        fun i=>if i=0 then .stay else .right⟩:=by
    rw [mode]
    exact texHierarchyBinaryCounterCarryRowMaterial _ one
  obtain ⟨done,h0,h1,source,output⟩:=texHierarchyOrdinaryCounterWriteStepMaterial
    texHierarchyPhysicalBinaryCounterTableMaterial c 1 (some false) _ row
  exact ⟨done,h0.trans (Int.add_zero _),h1,source,output⟩

/-- One actual carried unary input increment is advanced through
r trailing binary ones. Exactly r physical instructions reset
those cells to zero, and every other cell and the input tape
remain untouched. -/
theorem texHierarchyPhysicalBinaryCarrySweepMaterial (r : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=1)
    (ones : ∀ j<r,c.tape (1,c.heads 1+Int.ofNat j)=some true):
    let out:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) r c
    out.state=1 ∧ out.heads 0=c.heads 0 ∧ out.heads 1=c.heads 1+Int.ofNat r ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if c.heads 1≤z∧z<c.heads 1+Int.ofNat r then some false else c.tape (1,z)) :=by
  induction r generalizing c with
  | zero=>
    intro out
    refine ⟨mode,rfl,(Int.add_zero _).symm,fun _=>rfl,?_⟩
    intro z
    change c.tape (1,z)=(if c.heads 1≤z∧z<c.heads 1+Int.ofNat 0 then some false else c.tape (1,z))
    have outside : ¬(c.heads 1≤z∧z<c.heads 1+Int.ofNat 0):=by
      simp only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero]
      omega
    rw [ite_eq_right outside]
  | succ r ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) r c
    obtain ⟨live,h0,h1,source,output⟩:=ih c mode (fun j hj=>ones j (by omega))
    have one : before.tape (1,before.heads 1)=some true:=by
      rw [h1,output]
      have outside : ¬(c.heads 1≤c.heads 1+Int.ofNat r∧c.heads 1+Int.ofNat r<c.heads 1+Int.ofNat r):=by omega
      rw [ite_eq_right outside]
      exact ones r (by omega)
    obtain ⟨done,final0,final1,finalSource,finalOutput⟩:=texHierarchyPhysicalBinaryCarryStepMaterial before live one
    have same : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial before:=
      texHierarchyPrimitiveRunLastStepMaterial _ r c
    rw [same]
    refine ⟨done,final0.trans h0,?_,?_,?_⟩
    · rw [final1,h1]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · intro z
      exact (finalSource z).trans (source z)
    · intro z
      rw [finalOutput,h1]
      by_cases last : z=c.heads 1+Int.ofNat r
      · have inside : c.heads 1≤z∧z<c.heads 1+Int.ofNat (r+1):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at last ⊢
          omega
        rw [ite_eq_left last,ite_eq_left inside]
      · rw [ite_eq_right last,output]
        have sameRange : (c.heads 1≤z∧z<c.heads 1+Int.ofNat r)↔
            (c.heads 1≤z∧z<c.heads 1+Int.ofNat (r+1)):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at last ⊢
          omega
        by_cases inside : c.heads 1≤z∧z<c.heads 1+Int.ofNat r
        · rw [ite_eq_left inside,ite_eq_left (sameRange.mp inside)]
        · have outside : ¬(c.heads 1≤z∧z<c.heads 1+Int.ofNat (r+1)):=fun yes=>inside (sameRange.mpr yes)
          rw [ite_eq_right inside,ite_eq_right outside]

end TwoTapes.Physical.Preparation
