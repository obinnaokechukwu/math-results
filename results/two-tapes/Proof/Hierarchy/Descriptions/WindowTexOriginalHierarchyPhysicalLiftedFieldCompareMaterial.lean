module
public import WindowTexOriginalHierarchyPhysicalFieldCompareResetFirstMaterial
public import WindowTexOriginalHierarchyPhysicalTwoHeadLiftRunMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalFieldControlMaterial:=Fin 5⊕(Bool×Fin 4)

/-- The actual measured field bank on two designated tapes of
a larger physical interpreter. This allows the same fixed bank
to compare state and scanned-symbol keys on separate scratch
tapes without moving or writing any other interpreter track. -/
theorem texHierarchyPhysicalLiftedFieldCompareMaterial {p : Nat}
    (i0 i1 : Fin p) (apart : i0≠i1) (n m : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p TexHierarchyPhysicalFieldControlMaterial (Option Bool))
    (mode : c.state=.inl 0)
    (left : ∀ j<n,c.tape (i0,c.heads i0+Int.ofNat j)=some true)
    (leftEnd : c.tape (i0,c.heads i0+Int.ofNat n)=some false)
    (right : ∀ j<m,c.tape (i1,c.heads i1+Int.ofNat j)=some true)
    (rightEnd : c.tape (i1,c.heads i1+Int.ofNat m)=some false)
    (sentinel : c.tape (i1,c.heads i1-1)=none):
    let T:=texHierarchyTwoHeadLiftTableMaterial i0 i1 texHierarchyPhysicalFieldCompareResetTableMaterial
    let paid:=(max n m+1)+1+(m+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid c
    out.state=.inr (decide (n=m),2) ∧ out.heads i0=c.heads i0+Int.ofNat n+1 ∧
    out.heads i1=c.heads i1 ∧ (∀ i,i≠i0 → i≠i1 → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<paid,∀ b,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠.inr (b,2)) :=by
  intro T paid out
  let raw:=texHierarchyTwoHeadProjectMaterial i0 i1 c
  let seed : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool):=⟨0,raw.heads,raw.tape⟩
  have inEq : raw=texHierarchyOrdinaryRetagMaterial Sum.inl seed:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact mode
    · rfl
    · rfl
  have leftChart : TexHierarchyUnaryCompareChartMaterial seed 0 n:=⟨left,leftEnd⟩
  have rightChart : TexHierarchyUnaryCompareChartMaterial seed 1 m:=⟨right,rightEnd⟩
  have home : seed.tape (1,seed.heads 1-1)=none:=sentinel
  let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldCompareResetTableMaterial)
    paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
  obtain ⟨verdict,h0,h1,echo⟩:=texHierarchyPhysicalFieldCompareResetMaterial n m seed rfl leftChart rightChart home
  have lifted:=texHierarchyTwoHeadLiftRunMaterial i0 i1 apart texHierarchyPhysicalFieldCompareResetTableMaterial c paid
  have exactRun : texHierarchyTwoHeadProjectMaterial i0 i1 out=reached:=by
    calc
      _=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldCompareResetTableMaterial) paid raw:=lifted.1
      _=reached:=congrArg (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldCompareResetTableMaterial) paid) inEq
  have stateEq : out.state=reached.state:=congrArg (fun x=>x.state) exactRun
  have head0 : out.heads i0=reached.heads 0:=congrArg (fun x=>x.heads 0) exactRun
  have head1 : out.heads i1=reached.heads 1:=congrArg (fun x=>x.heads 1) exactRun
  have tape0 (z : Int) : out.tape (i0,z)=reached.tape (0,z):=congrArg (fun x=>x.tape (0,z)) exactRun
  have tape1 (z : Int) : out.tape (i1,z)=reached.tape (1,z):=congrArg (fun x=>x.tape (1,z)) exactRun
  refine ⟨stateEq.trans verdict,head0.trans h0,head1.trans h1,lifted.2.1,?_,?_⟩
  · funext z
    rcases z with ⟨i,z⟩
    by_cases first : i=i0
    · subst i
      exact (tape0 z).trans (congrFun echo (0,z))
    · by_cases second : i=i1
      · subst i
        exact (tape1 z).trans (congrFun echo (1,z))
      · exact lifted.2.2 i first second z
  · intro t ht b stop
    have each:=texHierarchyTwoHeadLiftRunMaterial i0 i1 apart texHierarchyPhysicalFieldCompareResetTableMaterial c t
    let atClock:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldCompareResetTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
    have exactAt : texHierarchyTwoHeadProjectMaterial i0 i1 (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c)=atClock:=by
      calc
        _=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldCompareResetTableMaterial) t raw:=each.1
        _=atClock:=congrArg (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldCompareResetTableMaterial) t) inEq
    have stateAt : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=atClock.state:=
      congrArg (fun x=>x.state) exactAt
    exact texHierarchyPhysicalFieldCompareResetFirstMaterial n m seed rfl leftChart rightChart t ht b (stateAt.symm.trans stop)

end TwoTapes.Physical.Preparation
