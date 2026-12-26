module
public import WindowTexOriginalHierarchyPhysicalTwoKeyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalThreeKeyControlMaterial:=
  TexHierarchyPhysicalKeyCarryControlMaterial⊕TexHierarchyPhysicalTwoKeyControlMaterial

def texHierarchyPhysicalThreeKeyGateMaterial (st : TexHierarchyPhysicalKeyCarryControlMaterial):
    Option TexHierarchyPhysicalTwoKeyControlMaterial:=
  (texHierarchyPhysicalKeyCarryGateMaterial st).map Sum.inl

/-- A fixed genuine three-key row comparison, using three
independent scratch key tapes and one read-only description.
The physical word alphabets and number of control modes do not
depend on any encoded finite machine's state/alphabet sizes. -/
def texHierarchyPhysicalThreeKeyTableMaterial {p : Nat} (tableHead key0 key1 key2 : Fin p):
    TexHierarchyOrdinaryTableMaterial p TexHierarchyPhysicalThreeKeyControlMaterial (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyPhysicalKeyCarryTableMaterial tableHead key0)
    (texHierarchyPhysicalTwoKeyTableMaterial tableHead key1 key2)
    texHierarchyPhysicalThreeKeyGateMaterial

/-- All three actual field-complete comparisons of a labeled row
in one measured physical execution. The final two Boolean bits
give the conjunction of the three equality tests, computed by
the literal carried finite control. The description head is now
on the first payload field. Every other physical head and every
physical tape address are restored. -/
theorem texHierarchyPhysicalThreeKeyMaterial {p : Nat}
    (tableHead key0 key1 key2 : Fin p)
    (a0 : tableHead≠key0) (a1 : tableHead≠key1) (a2 : tableHead≠key2)
    (keys01 : key0≠key1) (keys02 : key0≠key2) (keys12 : key1≠key2)
    (n0 m0 n1 m1 n2 m2 : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool))
    (mode : c.state=(true,.inl 0))
    (left0 : ∀ j<n0,c.tape (tableHead,c.heads tableHead+Int.ofNat j)=some true)
    (end0 : c.tape (tableHead,c.heads tableHead+Int.ofNat n0)=some false)
    (right0 : ∀ j<m0,c.tape (key0,c.heads key0+Int.ofNat j)=some true)
    (rightEnd0 : c.tape (key0,c.heads key0+Int.ofNat m0)=some false)
    (sentinel0 : c.tape (key0,c.heads key0-1)=none)
    (left1 : ∀ j<n1,c.tape (tableHead,c.heads tableHead+Int.ofNat n0+1+Int.ofNat j)=some true)
    (end1 : c.tape (tableHead,c.heads tableHead+Int.ofNat n0+1+Int.ofNat n1)=some false)
    (right1 : ∀ j<m1,c.tape (key1,c.heads key1+Int.ofNat j)=some true)
    (rightEnd1 : c.tape (key1,c.heads key1+Int.ofNat m1)=some false)
    (sentinel1 : c.tape (key1,c.heads key1-1)=none)
    (left2 : ∀ j<n2,c.tape (tableHead,c.heads tableHead+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat j)=some true)
    (end2 : c.tape (tableHead,c.heads tableHead+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2)=some false)
    (right2 : ∀ j<m2,c.tape (key2,c.heads key2+Int.ofNat j)=some true)
    (rightEnd2 : c.tape (key2,c.heads key2+Int.ofNat m2)=some false)
    (sentinel2 : c.tape (key2,c.heads key2-1)=none):
    let paid0:=(max n0 m0+1)+1+(m0+2)
    let paid1:=(max n1 m1+1)+1+(m1+2)
    let paid2:=(max n2 m2+1)+1+(m2+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
      (texHierarchyPhysicalThreeKeyTableMaterial tableHead key0 key1 key2)) (paid0+1+(paid1+1+paid2))
      (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.inr (decide (n0=m0)&&decide (n1=m1),.inr (decide (n2=m2),2))) ∧
    out.heads tableHead=c.heads tableHead+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2+1 ∧
    (∀ i,i≠tableHead → out.heads i=c.heads i) ∧ out.tape=c.tape :=by
  intro paid0 paid1 paid2 out
  let T:=texHierarchyPhysicalKeyCarryTableMaterial tableHead key0
  let U:=texHierarchyPhysicalTwoKeyTableMaterial tableHead key1 key2
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid0 c
  obtain ⟨_done,h0,hkey,parked,echo,early,hit⟩:=texHierarchyPhysicalKeyCarryGateMeasuredMaterial
    tableHead key0 a0 n0 m0 true c mode left0 end0 right0 rightEnd0 sentinel0
  have first : ∀ j<paid0,texHierarchyPhysicalThreeKeyGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j c).state=none:=by
    intro j hj
    have no : texHierarchyPhysicalKeyCarryGateMaterial
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j c).state=none:=early j hj
    exact congrArg (Option.map Sum.inl) no
  have gateHit : texHierarchyPhysicalThreeKeyGateMaterial mid.state=some (.inl (decide (n0=m0),.inl 0)):=by
    have exactHit : texHierarchyPhysicalKeyCarryGateMaterial mid.state=some (true&&decide (n0=m0),.inl 0):=hit
    exact congrArg (Option.map Sum.inl) exactHit
  let next : TexHierarchyOrdinaryConfigurationMaterial p TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool):=
    ⟨(decide (n0=m0),.inl 0),mid.heads,mid.tape⟩
  have next0 : next.heads tableHead=c.heads tableHead+Int.ofNat n0+1:=h0
  have nextKey1 : next.heads key1=c.heads key1:=parked key1 (Ne.symm a1) (Ne.symm keys01)
  have nextKey2 : next.heads key2=c.heads key2:=parked key2 (Ne.symm a2) (Ne.symm keys02)
  have sameTape : next.tape=c.tape:=echo
  have source1 : ∀ j<n1,next.tape (tableHead,next.heads tableHead+Int.ofNat j)=some true:=by
    intro j hj
    rw [sameTape,next0]
    exact left1 j hj
  have sourceEnd1 : next.tape (tableHead,next.heads tableHead+Int.ofNat n1)=some false:=by
    rw [sameTape,next0];exact end1
  have scratch1 : ∀ j<m1,next.tape (key1,next.heads key1+Int.ofNat j)=some true:=by
    intro j hj
    rw [sameTape,nextKey1];exact right1 j hj
  have scratchEnd1 : next.tape (key1,next.heads key1+Int.ofNat m1)=some false:=by rw [sameTape,nextKey1];exact rightEnd1
  have scratchHome1 : next.tape (key1,next.heads key1-1)=none:=by rw [sameTape,nextKey1];exact sentinel1
  have source2 : ∀ j<n2,next.tape (tableHead,next.heads tableHead+Int.ofNat n1+1+Int.ofNat j)=some true:=by
    intro j hj
    rw [sameTape,next0]
    exact left2 j hj
  have sourceEnd2 : next.tape (tableHead,next.heads tableHead+Int.ofNat n1+1+Int.ofNat n2)=some false:=by
    rw [sameTape,next0];exact end2
  have scratch2 : ∀ j<m2,next.tape (key2,next.heads key2+Int.ofNat j)=some true:=by
    intro j hj
    rw [sameTape,nextKey2];exact right2 j hj
  have scratchEnd2 : next.tape (key2,next.heads key2+Int.ofNat m2)=some false:=by rw [sameTape,nextKey2];exact rightEnd2
  have scratchHome2 : next.tape (key2,next.heads key2-1)=none:=by rw [sameTape,nextKey2];exact sentinel2
  obtain ⟨done,endHead,endParked,endTape⟩:=texHierarchyPhysicalTwoKeyMaterial tableHead key1 key2 a1 a2 keys12
    n1 m1 n2 m2 (decide (n0=m0)) next rfl source1 sourceEnd1 scratch1 scratchEnd1 scratchHome1
    source2 sourceEnd2 scratch2 scratchEnd2 scratchHome2
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (paid1+1+paid2)
        (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalThreeKeyGateMaterial c paid0 (paid1+1+paid2)
      (.inl (decide (n0=m0),.inl 0)) first gateHit
  rw [actual]
  refine ⟨congrArg Sum.inr done,?_,?_,endTape.trans sameTape⟩
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (paid1+1+paid2)
      (texHierarchyOrdinaryRetagMaterial Sum.inl next)).heads tableHead=_
    rw [endHead,next0]
  · intro i notTable
    have firstHeld : next.heads i=c.heads i:=by
      by_cases select : i=key0
      · subst i;exact hkey
      · exact parked i notTable select
    exact (endParked i notTable).trans firstHeld

end TwoTapes.Physical.Preparation
