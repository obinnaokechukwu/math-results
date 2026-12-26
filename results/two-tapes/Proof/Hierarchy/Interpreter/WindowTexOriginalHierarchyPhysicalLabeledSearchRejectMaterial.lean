module
public import WindowTexOriginalHierarchyPhysicalLabeledSearchRowMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- One rejected labeled row is physically traversed in the same
fixed search-row table that compared its three keys. The actual
mismatch opens the paid payload bank, all five payload fields
are crossed, and the descriptor reaches the next row. No
physical cells are changed. The terminal count five is first. -/
theorem texHierarchyPhysicalLabeledSearchRejectMaterial
    (n0 m0 n1 m1 n2 m2 : Nat) (front : List Nat) (four : front.length=4) (last : Nat)
    (mismatch : (decide (n0=m0)&&decide (n1=m1)&&decide (n2=m2))=false)
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool))
    (mode : c.state=(true,.inl 0))
    (labels : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0) [n0,n1,n2])
    (payload : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z))
      (c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2+1) (front++[last]))
    (key0 : ∀ j<m0,c.tape (1,c.heads 1+Int.ofNat j)=some true)
    (end0 : c.tape (1,c.heads 1+Int.ofNat m0)=some false) (home0 : c.tape (1,c.heads 1-1)=none)
    (key1 : ∀ j<m1,c.tape (2,c.heads 2+Int.ofNat j)=some true)
    (end1 : c.tape (2,c.heads 2+Int.ofNat m1)=some false) (home1 : c.tape (2,c.heads 2-1)=none)
    (key2 : ∀ j<m2,c.tape (3,c.heads 3+Int.ofNat j)=some true)
    (end2 : c.tape (3,c.heads 3+Int.ofNat m2)=some false) (home2 : c.tape (3,c.heads 3-1)=none):
    let keyPaid:=texHierarchyPhysicalLabeledKeyPaidMaterial n0 m0 n1 m1 n2 m2
    let skipPaid:=texHierarchyUnaryFieldsLengthMaterial (front++[last])
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial)
      (keyPaid+1+skipPaid) seed
    out.state=.inr 5 ∧ out.heads 0=c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2+1+Int.ofNat skipPaid ∧
    (∀ i,i≠0 → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<keyPaid+1+skipPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) t seed).state≠.inr 5) :=by
  intro keyPaid skipPaid seed out
  let T:=texHierarchyPhysicalThreeKeyTableMaterial (0:Fin 4) 1 2 3
  let U:=texHierarchyPhysicalPayloadSkipTableMaterial (0:Fin 4)
  let rawSeed : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalThreeKeyControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) keyPaid rawSeed
  obtain ⟨_same,_done,head,parked,echo,early,gate⟩:=texHierarchyPhysicalLabeledSearchRowCompareMaterial
    n0 m0 n1 m1 n2 m2 c mode labels key0 end0 home0 key1 end1 home1 key2 end2 home2
  have gateExact : texHierarchyPhysicalLabeledSearchRowGateMaterial mid.state=
      (if decide (n0=m0)&&decide (n1=m1)&&decide (n2=m2) then none else some 0):=gate
  have hit : texHierarchyPhysicalLabeledSearchRowGateMaterial mid.state=some 0:=by
    rw [gateExact,mismatch]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 4 (Fin 7) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have payloadChart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>next.tape (0,z)) (next.heads 0) (front++[last]):=by
    have tapeExact : next.tape=c.tape:=echo
    have headExact : next.heads 0=c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2+1:=head
    rw [tapeExact,headExact]
    exact payload
  have five : (front++[last]).length=5:=by simp [four]
  obtain ⟨endMode,endHead,endParked,endTape⟩:=texHierarchyPhysicalPayloadSkipWholeMaterial 0 (front++[last]) five next rfl payloadChart
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) skipPaid next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalLabeledSearchRowGateMaterial rawSeed keyPaid skipPaid 0 early hit
  rw [actual]
  refine ⟨congrArg Sum.inr endMode,?_,?_,endTape.trans echo,?_⟩
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) skipPaid next).heads 0=_
    rw [endHead]
    exact congrArg (fun z=>z+Int.ofNat skipPaid) head
  · intro i other
    exact (endParked i other).trans (parked i other)
  · intro t ht premature
    have noRight : ∀ j<skipPaid,¬((texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) j next).state=5):=
      texHierarchyPhysicalPayloadSkipFirstMaterial (0:Fin 4) front four last next rfl payloadChart
    have never:=texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalLabeledSearchRowGateMaterial rawSeed
      keyPaid skipPaid 0 early hit (fun st=>st=5) noRight t ht
    exact never ⟨5,premature,rfl⟩

end TwoTapes.Physical.Preparation
