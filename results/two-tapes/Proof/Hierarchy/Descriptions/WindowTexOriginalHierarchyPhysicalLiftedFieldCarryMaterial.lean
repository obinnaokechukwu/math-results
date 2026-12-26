module
public import WindowTexOriginalHierarchyPhysicalLiftedFieldCompareMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalCarryMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual second/third field compares in the same finite
controller while a prior Boolean is retained in control. It has
the literal measured clock and firstness, unchanged physical
tapes and no extra hidden instructions. -/
theorem texHierarchyPhysicalLiftedFieldCarryMaterial {p : Nat}
    (i0 i1 : Fin p) (apart : i0≠i1) (n m : Nat) (b : Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial p TexHierarchyPhysicalFieldControlMaterial (Option Bool))
    (mode : c.state=.inl 0)
    (left : ∀ j<n,c.tape (i0,c.heads i0+Int.ofNat j)=some true)
    (leftEnd : c.tape (i0,c.heads i0+Int.ofNat n)=some false)
    (right : ∀ j<m,c.tape (i1,c.heads i1+Int.ofNat j)=some true)
    (rightEnd : c.tape (i1,c.heads i1+Int.ofNat m)=some false)
    (sentinel : c.tape (i1,c.heads i1-1)=none):
    let raw:=texHierarchyTwoHeadLiftTableMaterial i0 i1 texHierarchyPhysicalFieldCompareResetTableMaterial
    let T:=texHierarchyOrdinaryCarryTableMaterial raw
    let paid:=(max n m+1)+1+(m+2)
    let seed:=texHierarchyOrdinaryRetagMaterial (fun q=>(b,q)) c
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid seed
    out.state=(b,.inr (decide (n=m),2)) ∧ out.heads i0=c.heads i0+Int.ofNat n+1 ∧
    out.heads i1=c.heads i1 ∧ (∀ i,i≠i0 → i≠i1 → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<paid,∀ d,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state.2≠.inr (d,2)) :=by
  intro raw T paid seed out
  obtain ⟨done,h0,h1,parked,echo,first⟩:=texHierarchyPhysicalLiftedFieldCompareMaterial i0 i1 apart n m c mode
    left leftEnd right rightEnd sentinel
  have same : out=texHierarchyOrdinaryRetagMaterial (fun q=>(b,q))
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial raw) paid c):=
    texHierarchyOrdinaryCarryRunMaterial raw b c paid
  rw [same]
  refine ⟨congrArg (fun q=>(b,q)) done,h0,h1,parked,echo,?_⟩
  intro t ht d
  have current:=texHierarchyOrdinaryCarryRunMaterial raw b c t
  rw [current]
  exact first t ht d

end TwoTapes.Physical.Preparation
