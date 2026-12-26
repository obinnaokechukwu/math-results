module
public import WindowTexOriginalHierarchyPhysicalTwoUnaryHomeMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalThreeUnaryHomeGateMaterial (st : Fin 4):Option (Fin 4⊕Fin 4):=
  if st=2 then some (.inl 0) else none

def texHierarchyPhysicalThreeUnaryHomeTableMaterial {p : Nat} (h0 h1 h2 : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 4⊕(Fin 4⊕Fin 4)) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalUnaryHomeTableMaterial h0)
    (texHierarchyPhysicalTwoUnaryHomeTableMaterial h1 h2) texHierarchyPhysicalThreeUnaryHomeGateMaterial

/-- Three distinct physical unary heads return to their
independent marked starts with one fixed measured finite
table. The three local walks and both seams are actual paid
instructions. No other head or tape address is changed. -/
theorem texHierarchyPhysicalThreeUnaryHomeMaterial {p : Nat} (h0 h1 h2 : Fin p)
    (a01 : h0≠h1) (a02 : h0≠h2) (a12 : h1≠h2) (n0 n1 n2 : Nat) (start0 start1 start2 : Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool))
    (mode : c.state=0)
    (at0 : c.heads h0=start0+Int.ofNat n0) (marks0 : ∀ i<n0,c.tape (h0,start0+Int.ofNat i)=some true)
    (home0 : c.tape (h0,start0-1)=none)
    (at1 : c.heads h1=start1+Int.ofNat n1) (marks1 : ∀ i<n1,c.tape (h1,start1+Int.ofNat i)=some true)
    (home1 : c.tape (h1,start1-1)=none)
    (at2 : c.heads h2=start2+Int.ofNat n2) (marks2 : ∀ i<n2,c.tape (h2,start2+Int.ofNat i)=some true)
    (home2 : c.tape (h2,start2-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalThreeUnaryHomeTableMaterial h0 h1 h2))
      (n0+2+1+(n1+2+1+(n2+2))) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.inr 2) ∧ out.heads h0=start0 ∧ out.heads h1=start1 ∧ out.heads h2=start2 ∧
    (∀ i,i≠h0 → i≠h1 → i≠h2 → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<n0+2+1+(n1+2+1+(n2+2)),(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalThreeUnaryHomeTableMaterial h0 h1 h2))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.inr 2)) :=by
  intro out
  let T:=texHierarchyPhysicalUnaryHomeTableMaterial h0
  let U:=texHierarchyPhysicalTwoUnaryHomeTableMaterial h1 h2
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n0+2) c
  obtain ⟨done,head0,parked,echo,first⟩:=texHierarchyPhysicalUnaryHomeChartMaterial h0 n0 start0 c mode at0 marks0 home0
  have early : ∀ t<n0+2,texHierarchyPhysicalThreeUnaryHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    have absent : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠2:=first t ht
    unfold texHierarchyPhysicalThreeUnaryHomeGateMaterial
    rw [ite_eq_right absent]
  have hit : texHierarchyPhysicalThreeUnaryHomeGateMaterial mid.state=some (.inl 0):=by
    have state : mid.state=2:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have sameTape : next.tape=c.tape:=echo
  have nextHead1 : next.heads h1=start1+Int.ofNat n1:=(parked h1 (Ne.symm a01)).trans at1
  have nextHead2 : next.heads h2=start2+Int.ofNat n2:=(parked h2 (Ne.symm a02)).trans at2
  have nextMarks1 : ∀ i<n1,next.tape (h1,start1+Int.ofNat i)=some true:=by intro i hi;rw [sameTape];exact marks1 i hi
  have nextHome1 : next.tape (h1,start1-1)=none:=by rw [sameTape];exact home1
  have nextMarks2 : ∀ i<n2,next.tape (h2,start2+Int.ofNat i)=some true:=by intro i hi;rw [sameTape];exact marks2 i hi
  have nextHome2 : next.tape (h2,start2-1)=none:=by rw [sameTape];exact home2
  obtain ⟨endMode,endHead1,endHead2,endParked,endTape,endFirst⟩:=texHierarchyPhysicalTwoUnaryHomeMaterial h1 h2 a12 n1 n2 start1 start2
    next rfl nextHead1 nextMarks1 nextHome1 nextHead2 nextMarks2 nextHome2
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n1+2+1+(n2+2)) (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalThreeUnaryHomeGateMaterial c (n0+2) (n1+2+1+(n2+2))
      (.inl 0) early hit
  rw [actual]
  refine ⟨congrArg Sum.inr endMode,(endParked h0 a01 a02).trans head0,endHead1,endHead2,?_,endTape.trans sameTape,?_⟩
  · intro i firstOther secondOther thirdOther
    exact (endParked i secondOther thirdOther).trans (parked i firstOther)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalThreeUnaryHomeGateMaterial c (n0+2) (n1+2+1+(n2+2))
      (.inl 0) early hit (fun q=>q=.inr 2) (fun j hj=>endFirst j hj) t ht) ⟨.inr 2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
