module
public import WindowTexOriginalHierarchyPhysicalInputLengthFirstMaterial
public import WindowTexOriginalHierarchyPhysicalTwoHeadLiftRunMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual binary input length scan on two designated physical tapes, with exact source and unrelated tape custody. -/
theorem texHierarchyPhysicalInputLengthLiftedMaterial {p : Nat} (source target : Fin p)
    (apart : source≠target)
    (n : Nat) (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool)) (mode : c.state=0)
    (ones : ∀ i<n,c.tape (source,c.heads source+Int.ofNat i)≠none)
    (delimiter : c.tape (source,c.heads source+Int.ofNat n)=none)
    (sentinel : c.tape (target,c.heads target-1)≠some true) :
    let T:=texHierarchyTwoHeadLiftTableMaterial source target (texHierarchyPhysicalInputLengthTableMaterial)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*n+2) c
    out.state=2 ∧ out.heads=c.heads ∧ (∀ z,out.tape (source,z)=c.tape (source,z)) ∧
    (∀ i<n,out.tape (target,c.heads target+Int.ofNat i)=some true) ∧
    out.tape (target,c.heads target+Int.ofNat n)=some false ∧
    (∀ z,z<c.heads target∨c.heads target+Int.ofNat n<z → out.tape (target,z)=c.tape (target,z)) ∧
    (∀ i,i≠target → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<2*n+2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠2) :=by
  intro T out
  let U:=texHierarchyPhysicalInputLengthTableMaterial
  let seed:=texHierarchyTwoHeadProjectMaterial source target c
  let small:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2*n+2) seed
  have home : seed.tape (1,seed.heads 1-1)≠some true:=sentinel
  obtain ⟨done,headEq,echo,marks,endMark,exterior⟩:=texHierarchyPhysicalInputLengthMeasuredMaterial n seed mode ones delimiter home
  have first:=texHierarchyPhysicalInputLengthFirstMaterial n seed mode ones delimiter home
  obtain ⟨project,parked,outerEcho⟩:=texHierarchyTwoHeadLiftRunMaterial source target apart U c (2*n+2)
  have state : out.state=small.state:=congrArg (fun x=>x.state) project
  have sourceHead : out.heads source=c.heads source:=(congrArg (fun x=>x.heads 0) project).trans (congrFun headEq 0)
  have targetHead : out.heads target=c.heads target:=(congrArg (fun x=>x.heads 1) project).trans (congrFun headEq 1)
  have allHeads : out.heads=c.heads:=by
    funext i
    by_cases atSource : i=source
    · subst i;exact sourceHead
    · by_cases atTarget : i=target
      · subst i;exact targetHead
      · exact parked i atSource atTarget
  have sourceTape (z : Int) : out.tape (source,z)=c.tape (source,z):=(congrArg (fun x=>x.tape (0,z)) project).trans (echo z)
  have targetTape (z : Int) : out.tape (target,z)=small.tape (1,z):=congrArg (fun x=>x.tape (1,z)) project
  refine ⟨state.trans done,allHeads,sourceTape,?_,?_,?_,?_,?_⟩
  · intro i hi;exact (targetTape _).trans (marks i hi)
  · exact (targetTape _).trans endMark
  · intro z hz;exact (targetTape z).trans (exterior z hz)
  · intro i hi z
    by_cases atSource : i=source
    · subst i;exact sourceTape z
    · exact outerEcho i atSource hi z
  · intro t ht impossible
    have eq:=(texHierarchyTwoHeadLiftRunMaterial source target apart U c t).1
    have stateEq : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) t seed).state:=congrArg (fun x=>x.state) eq
    exact first t ht (stateEq.symm.trans impossible)

end TwoTapes.Physical.Preparation
