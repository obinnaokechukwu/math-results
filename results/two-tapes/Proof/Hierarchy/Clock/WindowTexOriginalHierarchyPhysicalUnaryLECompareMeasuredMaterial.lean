module
public import WindowTexOriginalHierarchyPhysicalUnaryLECompareRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalUnaryLEPrefixMaterial (r : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0)
    (left : ∀ i<r,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (right : ∀ i<r,c.tape (1,c.heads 1+Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryLECompareTableMaterial) r c
    out.state=0 ∧ (∀ i,out.heads i=c.heads i+Int.ofNat r) ∧ out.tape=c.tape :=by
  induction r generalizing c with
  | zero=>exact ⟨mode,fun i=>(Int.add_zero _).symm,rfl⟩
  | succ r ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryLECompareTableMaterial) r c
    obtain ⟨live,heads,echo⟩:=ih c mode (fun i hi=>left i (by omega)) (fun i hi=>right i (by omega))
    have bit0 : before.tape (0,before.heads 0)=some true:=by rw [echo,heads];exact left r (by omega)
    have bit1 : before.tape (1,before.heads 1)=some true:=by rw [echo,heads];exact right r (by omega)
    have next:=texHierarchyPhysicalUnaryLEBothMaterial before live bit0 bit1
    have actual : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryLECompareTableMaterial before:=
      texHierarchyPrimitiveRunLastStepMaterial _ r c
    rw [actual,next]
    refine ⟨rfl,?_,echo⟩
    intro i
    change before.heads i+1=c.heads i+Int.ofNat (r+1)
    rw [heads]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
    omega

/-- Actual physical ≤ verdict on two unary templates after one
primitive row per common mark and the paid delimiter row.
All physical symbols are held; the two heads advance exactly
min(n,m), so resetting both is a bounded physical rewind. -/
theorem texHierarchyPhysicalUnaryLECompareMeasuredMaterial (n m : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0)
    (left : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (leftEnd : c.tape (0,c.heads 0+Int.ofNat n)=some false)
    (right : ∀ i<m,c.tape (1,c.heads 1+Int.ofNat i)=some true)
    (rightEnd : c.tape (1,c.heads 1+Int.ofNat m)=some false):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryLECompareTableMaterial) (min n m+1) c
    out.state=(if n≤m then 1 else 2) ∧ (∀ i,out.heads i=c.heads i+Int.ofNat (min n m)) ∧ out.tape=c.tape :=by
  intro out
  let r:=min n m
  let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryLECompareTableMaterial) r c
  obtain ⟨live,heads,echo⟩:=texHierarchyPhysicalUnaryLEPrefixMaterial r c mode
    (fun i hi=>left i (by dsimp [r] at hi;omega)) (fun i hi=>right i (by dsimp [r] at hi;omega))
  have actual : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryLECompareTableMaterial before:=
    texHierarchyPrimitiveRunLastStepMaterial _ r c
  by_cases order : n≤m
  · have minEq : r=n:=Nat.min_eq_left order
    have bit0 : before.tape (0,before.heads 0)=some false:=by rw [echo,heads,minEq];exact leftEnd
    have bit1 : before.tape (1,before.heads 1)=some (decide (n<m)):=by
      rw [echo,heads,minEq]
      by_cases less : n<m
      · simpa [less] using right n less
      · have equal : n=m:=by omega
        simpa [less,equal] using rightEnd
    have done:=texHierarchyPhysicalUnaryLEEndMaterial before live false (decide (n<m)) (by simp) bit0 bit1
    rw [actual,done,ite_eq_left order]
    refine ⟨rfl,?_,echo⟩
    intro i
    change before.heads i+0=c.heads i+Int.ofNat r
    rw [Int.add_zero,heads]
  · have less : m<n:=by omega
    have minEq : r=m:=Nat.min_eq_right (by omega)
    have bit0 : before.tape (0,before.heads 0)=some true:=by rw [echo,heads,minEq];exact left m less
    have bit1 : before.tape (1,before.heads 1)=some false:=by rw [echo,heads,minEq];exact rightEnd
    have done:=texHierarchyPhysicalUnaryLEEndMaterial before live true false (by simp) bit0 bit1
    rw [actual,done,ite_eq_right order]
    refine ⟨rfl,?_,echo⟩
    intro i
    change before.heads i+0=c.heads i+Int.ofNat r
    rw [Int.add_zero,heads]

end TwoTapes.Physical.Preparation
