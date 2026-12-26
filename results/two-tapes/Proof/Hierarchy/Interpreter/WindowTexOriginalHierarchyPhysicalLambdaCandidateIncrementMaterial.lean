module
public import WindowTexOriginalHierarchyPhysicalUnaryIncrementFromStartMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalLambdaCandidateIncrementControlMaterial:=(Fin 4⊕Fin 4)⊕(Fin 3⊕(Fin 4⊕Fin 4))

def texHierarchyPhysicalLambdaCandidateIncrementGateMaterial (st : Fin 4⊕Fin 4):Option (Fin 3⊕(Fin 4⊕Fin 4)):=
  if st=.inr 2 then some (.inl 0) else none

def texHierarchyPhysicalLambdaCandidateIncrementTableMaterial :
    TexHierarchyOrdinaryTableMaterial 6 TexHierarchyPhysicalLambdaCandidateIncrementControlMaterial (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalUnaryAppendHomeTableMaterial (0:Fin 6))
    (texHierarchyPhysicalUnaryIncrementStartTableMaterial (1:Fin 6)) texHierarchyPhysicalLambdaCandidateIncrementGateMaterial

/-- Both physical copies of the current candidate are increased
by one on the same fixed table. The first copy is already at
its attained delimiter after the product; the second is at its
first cell. Both are returned to their original left starts and
all four other tapes/heads are preserved. -/
theorem texHierarchyPhysicalLambdaCandidateIncrementMaterial (n : Nat) (start0 start1 : Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 4) (Option Bool)) (mode : c.state=0)
    (at0 : c.heads 0=start0+Int.ofNat n) (at1 : c.heads 1=start1)
    (marks0 : ∀ i<n,c.tape (0,start0+Int.ofNat i)=some true)
    (end0 : c.tape (0,c.heads 0)=some false) (home0 : c.tape (0,start0-1)=none)
    (marks1 : ∀ i<n,c.tape (1,start1+Int.ofNat i)=some true)
    (end1 : c.tape (1,start1+Int.ofNat n)=some false) (home1 : c.tape (1,start1-1)=none):
    let paid0:=2+1+(n+1+2)
    let paid1:=n+1+1+(2+1+(n+1+2))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaCandidateIncrementTableMaterial)
      (paid0+1+paid1) (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    out.state=.inr (.inr (.inr 2)) ∧ out.heads 0=start0 ∧ out.heads 1=start1 ∧
    (∀ i<n+1,out.tape (0,start0+Int.ofNat i)=some true) ∧ out.tape (0,start0+Int.ofNat (n+1))=some false ∧ out.tape (0,start0-1)=none ∧
    (∀ i<n+1,out.tape (1,start1+Int.ofNat i)=some true) ∧ out.tape (1,start1+Int.ofNat (n+1))=some false ∧ out.tape (1,start1-1)=none ∧
    (∀ i,i≠0 → i≠1 → out.heads i=c.heads i) ∧ (∀ i,i≠0 → i≠1 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<paid0+1+paid1,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaCandidateIncrementTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr (.inr (.inr 2))) :=by
  intro paid0 paid1 out
  let T:=texHierarchyPhysicalUnaryAppendHomeTableMaterial (0:Fin 6)
  let U:=texHierarchyPhysicalUnaryIncrementStartTableMaterial (1:Fin 6)
  let rawSeed : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 4⊕Fin 4) (Option Bool):=texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid0 rawSeed
  obtain ⟨done,head0,output0,outputEnd0,outputHome0,parked,echo,first⟩:=texHierarchyPhysicalUnaryAppendHomeMaterial (0:Fin 6) n start0 c mode at0 marks0 end0 home0
  have early : ∀ t<paid0,texHierarchyPhysicalLambdaCandidateIncrementGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state=none:=by
    intro t ht
    have absent : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state≠.inr 2:=first t ht
    unfold texHierarchyPhysicalLambdaCandidateIncrementGateMaterial
    rw [ite_eq_right absent]
  have hit : texHierarchyPhysicalLambdaCandidateIncrementGateMaterial mid.state=some (.inl 0):=by
    have state : mid.state=.inr 2:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 3) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have nextHead : next.heads 1=start1:=(parked 1 (by decide)).trans at1
  have nextMarks : ∀ i<n,next.tape (1,next.heads 1+Int.ofNat i)=some true:=by
    intro i hi
    rw [nextHead]
    exact (echo 1 (by decide) _).trans (marks1 i hi)
  have nextEnd : next.tape (1,next.heads 1+Int.ofNat n)=some false:=by
    rw [nextHead]
    exact (echo 1 (by decide) _).trans end1
  have nextHome : next.tape (1,next.heads 1-1)=none:=by
    rw [nextHead]
    exact (echo 1 (by decide) _).trans home1
  obtain ⟨endMode,endHead,endMarks,endDelimiter,endSentinel,endParked,endEcho,endFirst⟩:=
    texHierarchyPhysicalUnaryIncrementFromStartMaterial (1:Fin 6) n next rfl nextMarks nextEnd nextHome
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) paid1 (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalLambdaCandidateIncrementGateMaterial rawSeed paid0 paid1 (.inl 0) early hit
  rw [actual]
  refine ⟨congrArg Sum.inr endMode,(endParked 0 (by decide)).trans head0,endHead.trans nextHead,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (endEcho 0 (by decide) _).trans (output0 i hi)
  · exact (endEcho 0 (by decide) _).trans outputEnd0
  · exact (endEcho 0 (by decide) _).trans outputHome0
  · intro i hi
    have finalAt :=endHead.trans nextHead
    have mark:=endMarks i hi
    rw [finalAt] at mark
    exact mark
  · have finalAt:=endHead.trans nextHead
    rw [finalAt] at endDelimiter
    exact endDelimiter
  · have finalAt:=endHead.trans nextHead
    rw [finalAt] at endSentinel
    exact endSentinel
  · intro i left right
    exact (endParked i right).trans (parked i left)
  · intro i left right z
    exact (endEcho i right z).trans (echo i left z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalLambdaCandidateIncrementGateMaterial rawSeed paid0 paid1
      (.inl 0) early hit (fun q=>q=.inr (.inr 2)) (fun j hj=>endFirst j hj) t ht) ⟨.inr (.inr 2),impossible,rfl⟩

end TwoTapes.Physical.Preparation
