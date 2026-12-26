module
public import WindowTexOriginalHierarchyPhysicalUnaryHomeChartMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalTwoUnaryHomeGateMaterial (st : Fin 4):Option (Fin 4):=
  if st=2 then some 0 else none

def texHierarchyPhysicalTwoUnaryHomeTableMaterial {p : Nat} (h0 h1 : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 4⊕Fin 4) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalUnaryHomeTableMaterial h0)
    (texHierarchyPhysicalUnaryHomeTableMaterial h1) texHierarchyPhysicalTwoUnaryHomeGateMaterial

/-- Two exact unary heads are physically reset in sequence by
one fixed finite table. Both measured return strokes and the
explicit stationary seam are charged. The second head/mark
chart is from the same attained first return, since all cells
and unrelated heads were physically held. -/
theorem texHierarchyPhysicalTwoUnaryHomeMaterial {p : Nat} (h0 h1 : Fin p) (apart : h0≠h1)
    (n0 n1 : Nat) (start0 start1 : Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool))
    (mode : c.state=0)
    (at0 : c.heads h0=start0+Int.ofNat n0) (marks0 : ∀ i<n0,c.tape (h0,start0+Int.ofNat i)=some true)
    (home0 : c.tape (h0,start0-1)=none)
    (at1 : c.heads h1=start1+Int.ofNat n1) (marks1 : ∀ i<n1,c.tape (h1,start1+Int.ofNat i)=some true)
    (home1 : c.tape (h1,start1-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalTwoUnaryHomeTableMaterial h0 h1))
      (n0+2+1+(n1+2)) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr 2 ∧ out.heads h0=start0 ∧ out.heads h1=start1 ∧
    (∀ i,i≠h0 → i≠h1 → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<n0+2+1+(n1+2),(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalTwoUnaryHomeTableMaterial h0 h1))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 2) :=by
  intro out
  let T:=texHierarchyPhysicalUnaryHomeTableMaterial h0
  let U:=texHierarchyPhysicalUnaryHomeTableMaterial h1
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n0+2) c
  obtain ⟨done,head0,parked,echo,first⟩:=texHierarchyPhysicalUnaryHomeChartMaterial h0 n0 start0 c mode at0 marks0 home0
  have early : ∀ t<n0+2,texHierarchyPhysicalTwoUnaryHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    have absent : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠2:=first t ht
    unfold texHierarchyPhysicalTwoUnaryHomeGateMaterial
    rw [ite_eq_right absent]
  have hit : texHierarchyPhysicalTwoUnaryHomeGateMaterial mid.state=some 0:=by
    have state : mid.state=2:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have sameTape : next.tape=c.tape:=echo
  have nextHead : next.heads h1=start1+Int.ofNat n1:=(parked h1 (Ne.symm apart)).trans at1
  have nextMarks : ∀ i<n1,next.tape (h1,start1+Int.ofNat i)=some true:=by intro i hi;rw [sameTape];exact marks1 i hi
  have nextHome : next.tape (h1,start1-1)=none:=by rw [sameTape];exact home1
  obtain ⟨endMode,endHead,endParked,endTape,endFirst⟩:=texHierarchyPhysicalUnaryHomeChartMaterial h1 n1 start1 next rfl nextHead nextMarks nextHome
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n1+2) next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalTwoUnaryHomeGateMaterial c (n0+2) (n1+2) 0 early hit
  rw [actual]
  refine ⟨congrArg Sum.inr endMode,(endParked h0 apart).trans head0,endHead,?_,endTape.trans sameTape,?_⟩
  · intro i firstOther secondOther
    exact (endParked i secondOther).trans (parked i firstOther)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalTwoUnaryHomeGateMaterial c (n0+2) (n1+2) 0
      early hit (fun q=>q=2) (fun j hj=>endFirst j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
