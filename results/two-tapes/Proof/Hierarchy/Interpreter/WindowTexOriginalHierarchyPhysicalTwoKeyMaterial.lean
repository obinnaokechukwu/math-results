module
public import WindowTexOriginalHierarchyPhysicalKeyCarryGateMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalTwoKeyControlMaterial:=TexHierarchyPhysicalKeyCarryControlMaterial⊕TexHierarchyPhysicalKeyCarryControlMaterial

def texHierarchyPhysicalTwoKeyTableMaterial {p : Nat} (tableHead key1 key2 : Fin p):
    TexHierarchyOrdinaryTableMaterial p TexHierarchyPhysicalTwoKeyControlMaterial (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyPhysicalKeyCarryTableMaterial tableHead key1)
    (texHierarchyPhysicalKeyCarryTableMaterial tableHead key2)
    texHierarchyPhysicalKeyCarryGateMaterial

/-- Two consecutive true read-only labeled fields on one literal
fixed physical table. Each scratch head is restored, so all
nontable physical heads and every physical tape cell are held.
The second compares at the actually reached next descriptor
field, and its first bit records the measured first match. -/
theorem texHierarchyPhysicalTwoKeyMaterial {p : Nat}
    (tableHead key1 key2 : Fin p) (a1 : tableHead≠key1) (a2 : tableHead≠key2) (keys : key1≠key2)
    (n1 m1 n2 m2 : Nat) (b : Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial p TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool))
    (mode : c.state=(b,.inl 0))
    (left1 : ∀ j<n1,c.tape (tableHead,c.heads tableHead+Int.ofNat j)=some true)
    (end1 : c.tape (tableHead,c.heads tableHead+Int.ofNat n1)=some false)
    (right1 : ∀ j<m1,c.tape (key1,c.heads key1+Int.ofNat j)=some true)
    (rightEnd1 : c.tape (key1,c.heads key1+Int.ofNat m1)=some false)
    (sentinel1 : c.tape (key1,c.heads key1-1)=none)
    (left2 : ∀ j<n2,c.tape (tableHead,c.heads tableHead+Int.ofNat n1+1+Int.ofNat j)=some true)
    (end2 : c.tape (tableHead,c.heads tableHead+Int.ofNat n1+1+Int.ofNat n2)=some false)
    (right2 : ∀ j<m2,c.tape (key2,c.heads key2+Int.ofNat j)=some true)
    (rightEnd2 : c.tape (key2,c.heads key2+Int.ofNat m2)=some false)
    (sentinel2 : c.tape (key2,c.heads key2-1)=none):
    let paid1:=(max n1 m1+1)+1+(m1+2)
    let paid2:=(max n2 m2+1)+1+(m2+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
      (texHierarchyPhysicalTwoKeyTableMaterial tableHead key1 key2)) (paid1+1+paid2)
      (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (b&&decide (n1=m1),.inr (decide (n2=m2),2)) ∧
    out.heads tableHead=c.heads tableHead+Int.ofNat n1+1+Int.ofNat n2+1 ∧
    (∀ i,i≠tableHead → out.heads i=c.heads i) ∧ out.tape=c.tape :=by
  intro paid1 paid2 out
  let T:=texHierarchyPhysicalKeyCarryTableMaterial tableHead key1
  let U:=texHierarchyPhysicalKeyCarryTableMaterial tableHead key2
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid1 c
  obtain ⟨done,h0,h1,parked,echo,early,hit⟩:=texHierarchyPhysicalKeyCarryGateMeasuredMaterial
    tableHead key1 a1 n1 m1 b c mode left1 end1 right1 rightEnd1 sentinel1
  let next : TexHierarchyOrdinaryConfigurationMaterial p TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool):=
    ⟨(b&&decide (n1=m1),.inl 0),mid.heads,mid.tape⟩
  have next0 : next.heads tableHead=c.heads tableHead+Int.ofNat n1+1:=h0
  have nextKey : next.heads key2=c.heads key2:=parked key2 (Ne.symm a2) (Ne.symm keys)
  have sameTape : next.tape=c.tape:=echo
  have source2 : ∀ j<n2,next.tape (tableHead,next.heads tableHead+Int.ofNat j)=some true:=by
    intro j hj
    rw [sameTape,next0]
    exact left2 j hj
  have sourceEnd2 : next.tape (tableHead,next.heads tableHead+Int.ofNat n2)=some false:=by
    rw [sameTape,next0]
    exact end2
  have scratch2 : ∀ j<m2,next.tape (key2,next.heads key2+Int.ofNat j)=some true:=by
    intro j hj
    rw [sameTape,nextKey]
    exact right2 j hj
  have scratchEnd : next.tape (key2,next.heads key2+Int.ofNat m2)=some false:=by rw [sameTape,nextKey];exact rightEnd2
  have scratchHome : next.tape (key2,next.heads key2-1)=none:=by rw [sameTape,nextKey];exact sentinel2
  obtain ⟨endMode,end0,endKey,endParked,endTape,_early,_hit⟩:=texHierarchyPhysicalKeyCarryGateMeasuredMaterial
    tableHead key2 a2 n2 m2 (b&&decide (n1=m1)) next rfl source2 sourceEnd2 scratch2 scratchEnd scratchHome
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) paid2 next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalKeyCarryGateMaterial c paid1 paid2
      (b&&decide (n1=m1),.inl 0) early hit
  rw [actual]
  refine ⟨congrArg Sum.inr endMode,?_,?_,endTape.trans sameTape⟩
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) paid2 next).heads tableHead=_
    rw [end0,next0]
  · intro i notTable
    have firstHeld : next.heads i=c.heads i:=by
      by_cases select : i=key1
      · subst i;exact h1
      · exact parked i notTable select
    by_cases select : i=key2
    · subst i
      exact endKey.trans firstHeld
    · exact (endParked i notTable select).trans firstHeld

end TwoTapes.Physical.Preparation
