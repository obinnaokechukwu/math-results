module
public import WindowTexOriginalHierarchyPhysicalLambdaCandidateIncrementMaterial
public import WindowTexOriginalHierarchyPhysicalThreeUnaryHomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalLambdaRecoveryControlMaterial:=TexHierarchyPhysicalLambdaCandidateIncrementControlMaterial⊕(Fin 4⊕(Fin 4⊕Fin 4))

def texHierarchyPhysicalLambdaRecoveryGateMaterial (st : TexHierarchyPhysicalLambdaCandidateIncrementControlMaterial):
    Option (Fin 4⊕(Fin 4⊕Fin 4)):=
  match st with
  | .inr (.inr (.inr q))=>if q=2 then some (.inl 0) else none
  | _=>none

def texHierarchyPhysicalLambdaRecoveryTableMaterial :
    TexHierarchyOrdinaryTableMaterial 6 TexHierarchyPhysicalLambdaRecoveryControlMaterial (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalLambdaCandidateIncrementTableMaterial
    (texHierarchyPhysicalThreeUnaryHomeTableMaterial 2 4 5) texHierarchyPhysicalLambdaRecoveryGateMaterial

/-- Actual recovery after one rejected integer candidate test.
The candidate copies are really incremented and returned; square,
product and comparison heads are physically reset from their
attained positions. All six heads are back at their respective
origins, new candidate marks are genuinely authored on two
tapes, and every other tape cell is preserved. -/
theorem texHierarchyPhysicalLambdaRecoveryMaterial (n r : Nat) (origin : Fin 6→Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 4) (Option Bool)) (mode : c.state=0)
    (at0 : c.heads 0=origin 0+Int.ofNat n) (at1 : c.heads 1=origin 1)
    (at2 : c.heads 2=origin 2+Int.ofNat (n*n)) (at3 : c.heads 3=origin 3)
    (at4 : c.heads 4=origin 4+Int.ofNat r) (at5 : c.heads 5=origin 5+Int.ofNat r)
    (marks0 : ∀ i<n,c.tape (0,origin 0+Int.ofNat i)=some true)
    (end0 : c.tape (0,c.heads 0)=some false) (home0 : c.tape (0,origin 0-1)=none)
    (marks1 : ∀ i<n,c.tape (1,origin 1+Int.ofNat i)=some true)
    (end1 : c.tape (1,origin 1+Int.ofNat n)=some false) (home1 : c.tape (1,origin 1-1)=none)
    (marks2 : ∀ i<n*n,c.tape (2,origin 2+Int.ofNat i)=some true) (home2 : c.tape (2,origin 2-1)=none)
    (marks4 : ∀ i<r,c.tape (4,origin 4+Int.ofNat i)=some true) (home4 : c.tape (4,origin 4-1)=none)
    (marks5 : ∀ i<r,c.tape (5,origin 5+Int.ofNat i)=some true) (home5 : c.tape (5,origin 5-1)=none):
    let incPaid:=(2+1+(n+1+2))+1+(n+1+1+(2+1+(n+1+2)))
    let resetPaid:=n*n+2+1+(r+2+1+(r+2))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaRecoveryTableMaterial)
      (incPaid+1+resetPaid)
      (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))
    out.state=.inr (.inr (.inr 2)) ∧ out.heads=origin ∧
    (∀ i<n+1,out.tape (0,origin 0+Int.ofNat i)=some true) ∧ out.tape (0,origin 0+Int.ofNat (n+1))=some false ∧ out.tape (0,origin 0-1)=none ∧
    (∀ i<n+1,out.tape (1,origin 1+Int.ofNat i)=some true) ∧ out.tape (1,origin 1+Int.ofNat (n+1))=some false ∧ out.tape (1,origin 1-1)=none ∧
    (∀ i,i≠0 → i≠1 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<incPaid+1+resetPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaRecoveryTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))).state≠.inr (.inr (.inr 2))) :=by
  intro incPaid resetPaid out
  let T:=texHierarchyPhysicalLambdaCandidateIncrementTableMaterial
  let U:=texHierarchyPhysicalThreeUnaryHomeTableMaterial (2:Fin 6) 4 5
  let rawSeed : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaCandidateIncrementControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) incPaid rawSeed
  obtain ⟨done,h0,h1,inc0,incEnd0,incHome0,inc1,incEnd1,incHome1,parked,echo,first⟩:=
    texHierarchyPhysicalLambdaCandidateIncrementMaterial n (origin 0) (origin 1) c mode at0 at1 marks0 end0 home0 marks1 end1 home1
  have early : ∀ t<incPaid,texHierarchyPhysicalLambdaRecoveryGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state
    have absent : st≠.inr (.inr (.inr 2)):=first t ht
    change texHierarchyPhysicalLambdaRecoveryGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr midState=>
      cases midState with
      | inl _=>rfl
      | inr tail=>
        cases tail with
        | inl _=>rfl
        | inr q=>
          have neq : q≠2:=by intro e;exact absent (by rw [eq,e])
          simp [texHierarchyPhysicalLambdaRecoveryGateMaterial,neq]
  have hit : texHierarchyPhysicalLambdaRecoveryGateMaterial mid.state=some (.inl 0):=by
    have state : mid.state=.inr (.inr (.inr 2)):=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have read2 : next.heads 2=origin 2+Int.ofNat (n*n):=(parked 2 (by decide) (by decide)).trans at2
  have read4 : next.heads 4=origin 4+Int.ofNat r:=(parked 4 (by decide) (by decide)).trans at4
  have read5 : next.heads 5=origin 5+Int.ofNat r:=(parked 5 (by decide) (by decide)).trans at5
  have nextMarks2 : ∀ i<n*n,next.tape (2,origin 2+Int.ofNat i)=some true:=by intro i hi;exact (echo 2 (by decide) (by decide) _).trans (marks2 i hi)
  have nextHome2 : next.tape (2,origin 2-1)=none:=(echo 2 (by decide) (by decide) _).trans home2
  have nextMarks4 : ∀ i<r,next.tape (4,origin 4+Int.ofNat i)=some true:=by intro i hi;exact (echo 4 (by decide) (by decide) _).trans (marks4 i hi)
  have nextHome4 : next.tape (4,origin 4-1)=none:=(echo 4 (by decide) (by decide) _).trans home4
  have nextMarks5 : ∀ i<r,next.tape (5,origin 5+Int.ofNat i)=some true:=by intro i hi;exact (echo 5 (by decide) (by decide) _).trans (marks5 i hi)
  have nextHome5 : next.tape (5,origin 5-1)=none:=(echo 5 (by decide) (by decide) _).trans home5
  obtain ⟨reset,head2,head4,head5,endParked,endTape,endFirst⟩:=texHierarchyPhysicalThreeUnaryHomeMaterial (2:Fin 6) 4 5
    (by decide) (by decide) (by decide) (n*n) r r (origin 2) (origin 4) (origin 5) next rfl
    read2 nextMarks2 nextHome2 read4 nextMarks4 nextHome4 read5 nextMarks5 nextHome5
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) resetPaid (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalLambdaRecoveryGateMaterial rawSeed incPaid resetPaid (.inl 0) early hit
  rw [actual]
  refine ⟨congrArg Sum.inr reset,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · funext i
    have which : i=0∨i=1∨i=2∨i=3∨i=4∨i=5:=by omega
    rcases which with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (endParked 0 (by decide) (by decide) (by decide)).trans h0
    · exact (endParked 1 (by decide) (by decide) (by decide)).trans h1
    · exact head2
    · exact (endParked 3 (by decide) (by decide) (by decide)).trans ((parked 3 (by decide) (by decide)).trans at3)
    · exact head4
    · exact head5
  · intro i hi
    exact (congrFun endTape (0,origin 0+Int.ofNat i)).trans (inc0 i hi)
  · exact (congrFun endTape (0,origin 0+Int.ofNat (n+1))).trans incEnd0
  · exact (congrFun endTape (0,origin 0-1)).trans incHome0
  · intro i hi
    exact (congrFun endTape (1,origin 1+Int.ofNat i)).trans (inc1 i hi)
  · exact (congrFun endTape (1,origin 1+Int.ofNat (n+1))).trans incEnd1
  · exact (congrFun endTape (1,origin 1-1)).trans incHome1
  · intro i left right z
    exact (congrFun endTape (i,z)).trans (echo i left right z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalLambdaRecoveryGateMaterial rawSeed incPaid resetPaid
      (.inl 0) early hit (fun q=>q=.inr (.inr 2)) (fun j hj=>endFirst j hj) t ht) ⟨.inr (.inr 2),impossible,rfl⟩

end TwoTapes.Physical.Preparation
