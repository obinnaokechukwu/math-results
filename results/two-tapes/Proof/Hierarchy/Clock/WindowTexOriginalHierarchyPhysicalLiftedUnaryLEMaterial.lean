module
public import WindowTexOriginalHierarchyPhysicalUnaryLECompareMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalTwoHeadLiftRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual unary ≤ comparator mounted on the two designated
physical tapes, with all other physical heads parked and every
tape held. The actual firstness comes from its measured common
prefix of true marks. -/
theorem texHierarchyPhysicalLiftedUnaryLEMaterial {p : Nat}
    (i0 i1 : Fin p) (apart : i0≠i1) (n m : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool)) (mode : c.state=0)
    (left : ∀ j<n,c.tape (i0,c.heads i0+Int.ofNat j)=some true)
    (leftEnd : c.tape (i0,c.heads i0+Int.ofNat n)=some false)
    (right : ∀ j<m,c.tape (i1,c.heads i1+Int.ofNat j)=some true)
    (rightEnd : c.tape (i1,c.heads i1+Int.ofNat m)=some false):
    let T:=texHierarchyTwoHeadLiftTableMaterial i0 i1 texHierarchyPhysicalUnaryLECompareTableMaterial
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (min n m+1) c
    out.state=(if n≤m then 1 else 2) ∧ out.heads i0=c.heads i0+Int.ofNat (min n m) ∧
    out.heads i1=c.heads i1+Int.ofNat (min n m) ∧ (∀ i,i≠i0 → i≠i1 → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<min n m+1,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=0) :=by
  intro T out
  let seed:=texHierarchyTwoHeadProjectMaterial i0 i1 c
  let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryLECompareTableMaterial) (min n m+1) seed
  obtain ⟨done,heads,echo⟩:=texHierarchyPhysicalUnaryLECompareMeasuredMaterial n m seed mode left leftEnd right rightEnd
  have lift:=texHierarchyTwoHeadLiftRunMaterial i0 i1 apart texHierarchyPhysicalUnaryLECompareTableMaterial c (min n m+1)
  have eq : texHierarchyTwoHeadProjectMaterial i0 i1 out=reached:=lift.1
  have stateEq : out.state=reached.state:=congrArg (fun x=>x.state) eq
  have head0 : out.heads i0=reached.heads 0:=congrArg (fun x=>x.heads 0) eq
  have head1 : out.heads i1=reached.heads 1:=congrArg (fun x=>x.heads 1) eq
  have tape0 (z : Int) : out.tape (i0,z)=reached.tape (0,z):=congrArg (fun x=>x.tape (0,z)) eq
  have tape1 (z : Int) : out.tape (i1,z)=reached.tape (1,z):=congrArg (fun x=>x.tape (1,z)) eq
  refine ⟨stateEq.trans done,head0.trans (heads 0),head1.trans (heads 1),lift.2.1,?_,?_⟩
  · funext z
    rcases z with ⟨i,z⟩
    by_cases select0 : i=i0
    · subst i;exact (tape0 z).trans (congrFun echo (0,z))
    · by_cases select1 : i=i1
      · subst i;exact (tape1 z).trans (congrFun echo (1,z))
      · exact lift.2.2 i select0 select1 z
  · intro t ht
    have priorRun:=texHierarchyPhysicalUnaryLEPrefixMaterial t seed mode
      (fun i hi=>left i (by omega)) (fun i hi=>right i (by omega))
    have exactAt := (texHierarchyTwoHeadLiftRunMaterial i0 i1 apart texHierarchyPhysicalUnaryLECompareTableMaterial c t).1
    have stateAt : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryLECompareTableMaterial) t seed).state:=
      congrArg (fun x=>x.state) exactAt
    exact stateAt.trans priorRun.1

end TwoTapes.Physical.Preparation
