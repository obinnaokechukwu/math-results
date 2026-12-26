module
public import WindowTexOriginalHierarchyPhysicalLiftedFieldCarryMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalKeyCarryControlMaterial:=Bool×TexHierarchyPhysicalFieldControlMaterial

/-- At the real field-complete terminal, accumulate the result
with the previous key consistency bit. All other states retain
their current phase. This finite gate is independent of field
lengths and of the description's machine size. -/
def texHierarchyPhysicalKeyCarryGateMaterial (st : TexHierarchyPhysicalKeyCarryControlMaterial):
    Option TexHierarchyPhysicalKeyCarryControlMaterial:=
  match st.2 with
  | .inl _=>none
  | .inr (b,q)=>if q=2 then some (st.1&&b,.inl 0) else none

def texHierarchyPhysicalKeyCarryTableMaterial {p : Nat} (tableHead keyHead : Fin p):
    TexHierarchyOrdinaryTableMaterial p TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool):=
  texHierarchyOrdinaryCarryTableMaterial
    (texHierarchyTwoHeadLiftTableMaterial tableHead keyHead texHierarchyPhysicalFieldCompareResetTableMaterial)

/-- One actual physical field bank with the first gate and its
measured accumulated Boolean. Thus a later field can be joined
to this same attained endpoint; no independent comparison or
new choice of scratch chart is introduced. -/
theorem texHierarchyPhysicalKeyCarryGateMeasuredMaterial {p : Nat}
    (i0 i1 : Fin p) (apart : i0≠i1) (n m : Nat) (b : Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial p TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool))
    (mode : c.state=(b,.inl 0))
    (left : ∀ j<n,c.tape (i0,c.heads i0+Int.ofNat j)=some true)
    (leftEnd : c.tape (i0,c.heads i0+Int.ofNat n)=some false)
    (right : ∀ j<m,c.tape (i1,c.heads i1+Int.ofNat j)=some true)
    (rightEnd : c.tape (i1,c.heads i1+Int.ofNat m)=some false)
    (sentinel : c.tape (i1,c.heads i1-1)=none):
    let T:=texHierarchyPhysicalKeyCarryTableMaterial i0 i1
    let paid:=(max n m+1)+1+(m+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid c
    out.state=(b,.inr (decide (n=m),2)) ∧ out.heads i0=c.heads i0+Int.ofNat n+1 ∧
    out.heads i1=c.heads i1 ∧ (∀ i,i≠i0 → i≠i1 → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<paid,texHierarchyPhysicalKeyCarryGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none) ∧
    texHierarchyPhysicalKeyCarryGateMaterial out.state=some (b&&decide (n=m),.inl 0) :=by
  intro T paid out
  let seed : TexHierarchyOrdinaryConfigurationMaterial p TexHierarchyPhysicalFieldControlMaterial (Option Bool):=
    ⟨.inl 0,c.heads,c.tape⟩
  have retag : c=texHierarchyOrdinaryRetagMaterial (fun q=>(b,q)) seed:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact mode
    · rfl
    · rfl
  obtain ⟨done,h0,h1,parked,echo,first⟩:=texHierarchyPhysicalLiftedFieldCarryMaterial i0 i1 apart n m b seed rfl
    left leftEnd right rightEnd sentinel
  have same : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid
      (texHierarchyOrdinaryRetagMaterial (fun q=>(b,q)) seed):=
    congrArg (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid) retag
  rw [same]
  refine ⟨done,h0,h1,parked,echo,?_,?_⟩
  · intro t ht
    have notDone :=first t ht
    let atClock:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c
    have sameAt : atClock=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
        (texHierarchyOrdinaryRetagMaterial (fun q=>(b,q)) seed):=
      congrArg (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t) retag
    have excludes : ∀ d,atClock.state.2≠.inr (d,2):=by
      intro d
      rw [sameAt]
      exact notDone d
    change texHierarchyPhysicalKeyCarryGateMaterial atClock.state=none
    cases qr : atClock.state.2 with
    | inl q=>simp [texHierarchyPhysicalKeyCarryGateMaterial,qr]
    | inr pair=>
      rcases pair with ⟨v,q⟩
      have no : q≠2:=by
        intro equal
        exact excludes v (by rw [qr,equal])
      simp [texHierarchyPhysicalKeyCarryGateMaterial,qr,no]
  · have doneExact : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid
        (texHierarchyOrdinaryRetagMaterial (fun q=>(b,q)) seed)).state=(b,.inr (decide (n=m),2)):=done
    rw [doneExact]
    simp [texHierarchyPhysicalKeyCarryGateMaterial]

end TwoTapes.Physical.Preparation
