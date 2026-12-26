module
public import WindowTexOriginalHierarchyPhysicalTwoKeyMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial
public import WindowTexOriginalHierarchyPhysicalThreeKeyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Two consecutive true read-only labeled fields on one literal
fixed physical table. Each scratch head is restored, so all
nontable physical heads and every physical tape cell are held.
The second compares at the actually reached next descriptor
field, and its first bit records the measured first match. -/
theorem texHierarchyPhysicalTwoKeyFirstMaterial {p : Nat}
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
    (∀ i,i≠tableHead → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<paid1+1+paid2,∀ b d,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
      (texHierarchyPhysicalTwoKeyTableMaterial tableHead key1 key2)) t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (b,.inr (d,2))) :=by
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
  obtain ⟨endMode,end0,endKey,endParked,endTape,endEarly,_hit⟩:=texHierarchyPhysicalKeyCarryGateMeasuredMaterial
    tableHead key2 a2 n2 m2 (b&&decide (n1=m1)) next rfl source2 sourceEnd2 scratch2 scratchEnd scratchHome
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) paid2 next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalKeyCarryGateMaterial c paid1 paid2
      (b&&decide (n1=m1),.inl 0) early hit
  rw [actual]
  refine ⟨congrArg Sum.inr endMode,?_,?_,endTape.trans sameTape,?_⟩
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

  · intro t ht b' d stop
    let bad : TexHierarchyPhysicalKeyCarryControlMaterial→Prop:=fun st=>∃ b d,st=(b,.inr (d,2))
    have noRight : ∀ j<paid2,¬bad (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) j next).state:=by
      intro j hj impossible
      obtain ⟨prev,verdict,eq⟩:=impossible
      have gateNone : texHierarchyPhysicalKeyCarryGateMaterial (texHierarchyPrimitiveRunMaterial
          (texHierarchyOrdinaryStepMaterial U) j next).state=none:=endEarly j hj
      rw [eq] at gateNone
      simp [texHierarchyPhysicalKeyCarryGateMaterial] at gateNone
    have never:=texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalKeyCarryGateMaterial c paid1 paid2
      (b&&decide (n1=m1),.inl 0) early hit bad noRight t ht
    exact never ⟨(b',.inr (d,2)),stop,b',d,rfl⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- All three actual field-complete comparisons of a labeled row
in one measured physical execution. The final two Boolean bits
give the conjunction of the three equality tests, computed by
the literal carried finite control. The description head is now
on the first payload field. Every other physical head and every
physical tape address are restored. -/
theorem texHierarchyPhysicalThreeKeyFirstMaterial {p : Nat}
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
    (∀ i,i≠tableHead → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<paid0+1+(paid1+1+paid2),∀ b d,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
      (texHierarchyPhysicalThreeKeyTableMaterial tableHead key0 key1 key2)) t
      (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.inr (b,.inr (d,2)))) :=by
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
  obtain ⟨done,endHead,endParked,endTape,endFirst⟩:=texHierarchyPhysicalTwoKeyFirstMaterial tableHead key1 key2 a1 a2 keys12
    n1 m1 n2 m2 (decide (n0=m0)) next rfl source1 sourceEnd1 scratch1 scratchEnd1 scratchHome1
    source2 sourceEnd2 scratch2 scratchEnd2 scratchHome2
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (paid1+1+paid2)
        (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalThreeKeyGateMaterial c paid0 (paid1+1+paid2)
      (.inl (decide (n0=m0),.inl 0)) first gateHit
  rw [actual]
  refine ⟨congrArg Sum.inr done,?_,?_,endTape.trans sameTape,?_⟩
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (paid1+1+paid2)
      (texHierarchyOrdinaryRetagMaterial Sum.inl next)).heads tableHead=_
    rw [endHead,next0]
  · intro i notTable
    have firstHeld : next.heads i=c.heads i:=by
      by_cases select : i=key0
      · subst i;exact hkey
      · exact parked i notTable select
    exact (endParked i notTable).trans firstHeld

  · intro t ht b' d stop
    let bad : TexHierarchyPhysicalTwoKeyControlMaterial→Prop:=fun st=>∃ b d,st=.inr (b,.inr (d,2))
    have noRight : ∀ j<paid1+1+paid2,¬bad (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) j
        (texHierarchyOrdinaryRetagMaterial Sum.inl next)).state:=by
      intro j hj impossible
      obtain ⟨prev,verdict,eq⟩:=impossible
      exact endFirst j hj prev verdict eq
    have never:=texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalThreeKeyGateMaterial c paid0 (paid1+1+paid2)
      (.inl (decide (n0=m0),.inl 0)) first gateHit bad noRight t ht
    exact never ⟨.inr (b',.inr (d,2)),stop,b',d,rfl⟩

end TwoTapes.Physical.Preparation
