module
public import WindowTexOriginalHierarchyPhysicalClockSelectProductMaterial
public import WindowTexOriginalHierarchyPhysicalLiftedUnaryProductProtectedMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalHierarchyPhysicalWholeClockMaterial
public import WindowTexOriginalHierarchyPhysicalInputClockMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact same actual clock select/product with independent
left sentinel explicitly retained at its original address. -/
theorem texHierarchyPhysicalClockSelectProductHomeMaterial (n : Nat) (origin : Fin 6→Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n) 1 origin
      (texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) c))
    (input : ∀ i<n,c.tape (6,c.heads 6+Int.ofNat i)=some true)
    (delimiter : c.tape (6,c.heads 6+Int.ofNat n)=some false) :
    let seed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool):=
      ⟨(texHierarchyPhysicalLambdaSeedMaterial (texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) c)).state,c.heads,c.tape⟩
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockSelectProductTableMaterial)
      (texHierarchyPhysicalClockSelectProductPaidMaterial n) (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
    let lambda:=texHierarchyClockLambdaMaterial n
    out.state=.inr 3 ∧ out.heads 11=c.heads 11+Int.ofNat (n*lambda) ∧
    (∀ i<n*lambda,out.tape (11,c.heads 11+Int.ofNat i)=some true) ∧
    out.tape (11,c.heads 11+Int.ofNat (n*lambda))=some false ∧
    (∀ z,out.tape (6,z)=c.tape (6,z)) ∧
    out.heads 1=origin 1 ∧ TexHierarchyPhysicalUnaryOperandMaterial out 1 (origin 1) lambda ∧ out.tape (11,c.heads 11-1)=c.tape (11,c.heads 11-1) :=by
  intro seed out lambda
  let T:=texHierarchyPhysicalPrefixLiftTableMaterial (r:=6) texHierarchyPhysicalLambdaLoopTableMaterial
  let U:=texHierarchyThreeHeadLiftTableMaterial (6:Fin 12) 1 11 texHierarchyPhysicalUnaryClockCopyTableMaterial
  let small:=texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) c
  let paid:=texHierarchyPhysicalLambdaSearchPaidMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n)
    (texHierarchyClockJMaterial n-1) 1
  let productPaid:=n*(2*lambda+3)+1
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid seed
  have localSeed : texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) seed=texHierarchyPhysicalLambdaSeedMaterial small:=rfl
  obtain ⟨done,head,chart⟩:=texHierarchyPhysicalLambdaSelectorMaterial n origin small frame
  have first:=texHierarchyPhysicalLambdaSelectorFirstMaterial n origin small frame
  have early : ∀ t<paid,texHierarchyPhysicalClockSelectProductGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    have projection:=(texHierarchyPhysicalPrefixLiftRunMaterial (r:=6) texHierarchyPhysicalLambdaLoopTableMaterial seed t).1
    rw [localSeed] at projection
    have state : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial) t
          (texHierarchyPhysicalLambdaSeedMaterial small)).state:=congrArg (fun x=>x.state) projection
    have absent : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state≠.inl (.inr 1):=by
      rw [state];exact first t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    change texHierarchyPhysicalClockSelectProductGateMaterial st=none
    cases eq : st with
    | inr _=>rfl
    | inl rest=>
      cases rest with
      | inl _=>rfl
      | inr q=>
        have neq : q≠1:=by
          intro same
          apply absent
          change st=.inl (.inr 1)
          rw [eq,same]
        simp [texHierarchyPhysicalClockSelectProductGateMaterial,neq]
  obtain ⟨projection,parked,echo⟩:=texHierarchyPhysicalPrefixLiftRunMaterial (r:=6) texHierarchyPhysicalLambdaLoopTableMaterial seed paid
  rw [localSeed] at projection
  have hit : texHierarchyPhysicalClockSelectProductGateMaterial mid.state=some 0:=by
    have state : mid.state=.inl (.inr 1):=(congrArg (fun x=>x.state) projection).trans done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have h6 : next.heads 6=c.heads 6:=parked 6 (by decide)
  have h11 : next.heads 11=c.heads 11:=parked 11 (by decide)
  have h1 : next.heads 1=origin 1:=(congrArg (fun x=>x.heads 1) projection).trans head
  have e6 (z : Int) : next.tape (6,z)=c.tape (6,z):=echo 6 (by decide) z
  have e1 (z : Int) :
      next.tape (1,z)=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
        paid (texHierarchyPhysicalLambdaSeedMaterial small)).tape (1,z):=congrArg (fun x=>x.tape (1,z)) projection
  have marks : ∀ i<n,next.tape (6,next.heads 6+Int.ofNat i)=some true:=by
    intro i hi;rw [h6];exact (e6 _).trans (input i hi)
  have inputEnd : next.tape (6,next.heads 6+Int.ofNat n)=some false:=by rw [h6];exact (e6 _).trans delimiter
  have template : ∀ i<lambda,next.tape (1,next.heads 1+Int.ofNat i)=some true:=by
    intro i hi;rw [h1];exact (e1 _).trans (chart.1 i hi)
  have templateEnd : next.tape (1,next.heads 1+Int.ofNat lambda)=some false:=by rw [h1];exact (e1 _).trans chart.2.1
  have templateHome : next.tape (1,next.heads 1-1)=none:=by rw [h1];exact (e1 _).trans chart.2.2
  have positive : 0<lambda:=(texHierarchyClockLambdaExactMaterial n).1
  obtain ⟨_bound,term,_sourceHead,templateHead,endHead,sourceEcho,templateEcho,written,endMark,_pArks,_eChos⟩:=
    texHierarchyPhysicalLiftedUnaryProductMaterial (6:Fin 12) 1 11 (by decide) (by decide) (by decide)
      n lambda positive next rfl marks inputEnd template templateEnd templateHome
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) productPaid next
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalClockSelectProductGateMaterial seed paid productPaid 0 early hit
  have outside:=(texHierarchyPhysicalLiftedUnaryProductProtectedMaterial (6:Fin 12) 1 11 (by decide) (by decide) (by decide)
      n lambda next rfl marks inputEnd template templateEnd templateHome).1
  refine ⟨?_,?_,?_,?_,?_,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];exact endHead.trans (congrArg (fun h=>h+Int.ofNat (n*lambda)) h11)
  · intro i hi;rw [actual,←h11];exact written i hi
  · rw [actual,←h11];exact endMark
  · intro z;rw [actual];exact (sourceEcho z).trans (e6 z)
  · rw [actual];exact templateHead.trans h1
  · intro i hi;rw [actual,←h1];exact (templateEcho _).trans (template i hi)
  · rw [actual,←h1];exact (templateEcho _).trans templateEnd
  · rw [actual,←h1];exact (templateEcho _).trans templateHome
  · rw [actual]
    exact (outside (c.heads 11-1) (Or.inl (by rw [h11];omega))).trans (echo 11 (by decide) _)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Actual entire original unary clock producer retains the original blank
immediately to the left of its true written clock (same table and clock). -/
theorem texHierarchyPhysicalWholeClockHomeMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool)) (mode : c.state=0)
    (input : ∀ i<n,c.tape (6,c.heads 6+Int.ofNat i)=some true)
    (delimiter : c.tape (6,c.heads 6+Int.ofNat n)=some false)
    (homes : ∀ j : Fin 12,c.tape (j,c.heads j-1)=none)
    (emptyN : ∀ i : Nat,c.tape (7,c.heads 7+Int.ofNat i)=none)
    (emptyJ : ∀ i : Nat,c.tape (10,c.heads 10+Int.ofNat i)=none) :
    let lambda:=texHierarchyClockLambdaMaterial n
    let leftSeed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl
      (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWholeClockTableMaterial)
      (texHierarchyPhysicalWholeClockPaidMaterial n) (texHierarchyOrdinaryRetagMaterial Sum.inl leftSeed)
    out.state=.inr (.inr 3) ∧ out.heads 11=c.heads 11+Int.ofNat (n*lambda) ∧
    (∀ i<n*lambda,out.tape (11,c.heads 11+Int.ofNat i)=some true) ∧
    out.tape (11,c.heads 11+Int.ofNat (n*lambda))=some false ∧
    (∀ z,out.tape (6,z)=c.tape (6,z)) ∧
    out.heads 1=c.heads 1 ∧ TexHierarchyPhysicalUnaryOperandMaterial out 1 (c.heads 1) lambda ∧ out.tape (11,c.heads 11-1)=none:=by
  intro lambda leftSeed out
  let T:=texHierarchyPhysicalClockReadyFromNTableMaterial
  let U:=texHierarchyPhysicalClockSelectProductTableMaterial
  let paid:=texHierarchyPhysicalClockReadyFromNPaidMaterial n
  let rightPaid:=texHierarchyPhysicalClockSelectProductPaidMaterial n
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid leftSeed
  let origin : Fin 6→Int:=fun i=>c.heads (Fin.castAdd 6 i)
  obtain ⟨done,frame,head6,tape6,head11,tape11,first⟩:=
    texHierarchyPhysicalClockReadyFromNMaterial n positive c mode input delimiter homes emptyN emptyJ
  have early : ∀ t<paid,texHierarchyPhysicalWholeClockGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t leftSeed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t leftSeed).state
    have absent : st≠.inr (.inr (.inr 2)):=first t ht
    change texHierarchyPhysicalWholeClockGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr tail=>
        cases tail with
        | inl _=>rfl
        | inr q=>
          have neq : q≠2:=by intro same;exact absent (by rw [eq,same])
          simp [texHierarchyPhysicalWholeClockGateMaterial,neq]
  have hit : texHierarchyPhysicalWholeClockGateMaterial mid.state=some (.inl (.inl (.inl (.inl (.inl 0))))):=by
    have state : mid.state=.inr (.inr (.inr 2)):=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have marks : ∀ i<n,next.tape (6,next.heads 6+Int.ofNat i)=some true:=by
    intro i hi
    have head : next.heads 6=c.heads 6:=head6
    rw [head]
    exact (tape6 _).trans (input i hi)
  have inputEnd : next.tape (6,next.heads 6+Int.ofNat n)=some false:=by
    have head : next.heads 6=c.heads 6:=head6
    rw [head]
    exact (tape6 _).trans delimiter
  obtain ⟨term,endHead,written,endMark,retained,templateHead,template,homeHeld⟩:=
    texHierarchyPhysicalClockSelectProductHomeMaterial n origin next frame marks inputEnd
  let rightSeed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool):=
    ⟨(texHierarchyPhysicalLambdaSeedMaterial (texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) next)).state,next.heads,next.tape⟩
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) rightPaid (texHierarchyOrdinaryRetagMaterial Sum.inl rightSeed)
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalWholeClockGateMaterial leftSeed paid rightPaid
      (.inl (.inl (.inl (.inl (.inl 0))))) early hit
  have home : next.heads 11=c.heads 11:=head11
  refine ⟨?_,?_,?_,?_,?_,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];exact endHead.trans (congrArg (fun h=>h+Int.ofNat (n*lambda)) home)
  · intro i hi;rw [actual,←home];exact written i hi
  · rw [actual,←home];exact endMark
  · intro z;rw [actual];exact (retained z).trans (tape6 z)
  · rw [actual];exact templateHead
  · intro i hi;rw [actual];exact template.1 i hi
  · rw [actual];exact template.2.1
  · rw [actual];exact template.2.2
  · rw [actual,←home]
    exact homeHeld.trans ((tape11 _).trans (by rw [home];exact homes 11))

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- The actual complete input-derived clock retains its own independent left
blank; no post-run logical coordinate is assumed to be a physical sentinel. -/
theorem texHierarchyPhysicalInputClockHomeMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 13 (Fin 4) (Option Bool)) (mode : c.state=0)
    (input : ∀ i<n,c.tape (12,c.heads 12+Int.ofNat i)≠none)
    (inputEnd : c.tape (12,c.heads 12+Int.ofNat n)=none)
    (homes : ∀ j : Fin 13,c.tape (j,c.heads j-1)=none)
    (emptyN : ∀ i : Nat,c.tape (7,c.heads 7+Int.ofNat i)=none)
    (emptyJ : ∀ i : Nat,c.tape (10,c.heads 10+Int.ofNat i)=none) :
    let lambda:=texHierarchyClockLambdaMaterial n
    let paid:=2*n+2+1+texHierarchyPhysicalWholeClockPaidMaterial n
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputClockTableMaterial) paid
      (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.inr (.inr 3)) ∧
    out.heads 11=c.heads 11+Int.ofNat (n*lambda) ∧
    (∀ i<n*lambda,out.tape (11,c.heads 11+Int.ofNat i)=some true) ∧
    out.tape (11,c.heads 11+Int.ofNat (n*lambda))=some false ∧
    out.heads 12=c.heads 12 ∧ (∀ z,out.tape (12,z)=c.tape (12,z)) ∧
    paid≤500005*(n*lambda) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputClockTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.inr (.inr 3))) ∧ out.tape (11,c.heads 11-1)=none :=by
  intro lambda paid out
  let T:=texHierarchyTwoHeadLiftTableMaterial (12:Fin 13) 6 texHierarchyPhysicalInputLengthTableMaterial
  let U:=texHierarchyPhysicalPrefixLiftTableMaterial (r:=1) texHierarchyPhysicalWholeClockTableMaterial
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*n+2) c
  have blank : c.tape (6,c.heads 6-1)≠some true:=by rw [homes];decide
  obtain ⟨done,heads,source,marks,endMark,exterior,echo,first⟩:=texHierarchyPhysicalInputLengthLiftedMaterial
    (12:Fin 13) 6 (by decide) n c mode input inputEnd blank
  have early : ∀ t<2*n+2,texHierarchyPhysicalInputClockGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    unfold texHierarchyPhysicalInputClockGateMaterial
    rw [ite_eq_right (first t ht)]
  have hit : texHierarchyPhysicalInputClockGateMaterial mid.state=some (.inl (.inl (.inl (.inl (.inl 0))))):=by
    have state : mid.state=2:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 13 (Fin 5) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  let small:=texHierarchyPhysicalPrefixProjectMaterial (p:=12) (r:=1) next
  have nextHeads : next.heads=c.heads:=heads
  have inputMarks : ∀ i<n,small.tape (6,small.heads 6+Int.ofNat i)=some true:=by
    intro i hi
    have h : small.heads 6=c.heads 6:=congrFun nextHeads 6
    rw [h]
    exact marks i hi
  have inputDelimiter : small.tape (6,small.heads 6+Int.ofNat n)=some false:=by
    have h : small.heads 6=c.heads 6:=congrFun nextHeads 6
    rw [h]
    exact endMark
  have homeMarks : ∀ j : Fin 12,small.tape (j,small.heads j-1)=none:=by
    intro j
    let f:=Fin.castAdd 1 j
    have h : small.heads j=c.heads f:=congrFun nextHeads f
    rw [h]
    by_cases at6 : f=6
    · have actual : c.heads 6-1<c.heads 6:=by omega
      change next.tape (f,c.heads f-1)=none
      rw [at6]
      exact (exterior _ (Or.inl actual)).trans (homes 6)
    · exact (echo f at6 _).trans (homes f)
  have scratchN : ∀ i : Nat,small.tape (7,small.heads 7+Int.ofNat i)=none:=by
    intro i
    have h : small.heads 7=c.heads 7:=congrFun nextHeads 7
    rw [h]
    exact (echo 7 (by decide) _).trans (emptyN i)
  have scratchJ : ∀ i : Nat,small.tape (10,small.heads 10+Int.ofNat i)=none:=by
    intro i
    have h : small.heads 10=c.heads 10:=congrFun nextHeads 10
    rw [h]
    exact (echo 10 (by decide) _).trans (emptyJ i)
  obtain ⟨term,head11,clock,endClock,_heldInput,_lambdaHead,_lambdaChart,homeClock⟩:=
    texHierarchyPhysicalWholeClockHomeMaterial n positive small rfl inputMarks inputDelimiter homeMarks scratchN scratchJ
  have rightFirst:=texHierarchyPhysicalWholeClockFirstMaterial n positive small rfl inputMarks inputDelimiter homeMarks scratchN scratchJ
  let seed : TexHierarchyOrdinaryConfigurationMaterial 13 TexHierarchyPhysicalWholeClockControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next))))
  let smallSeed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalWholeClockControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl small))))
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (texHierarchyPhysicalWholeClockPaidMaterial n) seed
  have localSeed : texHierarchyPhysicalPrefixProjectMaterial (p:=12) (r:=1) seed=smallSeed:=rfl
  obtain ⟨projection,parked,outerEcho⟩:=texHierarchyPhysicalPrefixLiftRunMaterial (r:=1) texHierarchyPhysicalWholeClockTableMaterial seed (texHierarchyPhysicalWholeClockPaidMaterial n)
  rw [localSeed] at projection
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalInputClockGateMaterial c (2*n+2) (texHierarchyPhysicalWholeClockPaidMaterial n)
      (.inl (.inl (.inl (.inl (.inl 0))))) early hit
  have source11 : small.heads 11=c.heads 11:=congrFun nextHeads 11
  have one : 1≤lambda:=(texHierarchyClockLambdaExactMaterial n).1
  have bound : n≤n*lambda:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n one
  have cost : texHierarchyPhysicalWholeClockPaidMaterial n≤500000*(n*lambda):=texHierarchyPhysicalWholeClockCostMaterial n positive
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr ((congrArg (fun x=>x.state) projection).trans term)
  · rw [actual];exact ((congrArg (fun x=>x.heads 11) projection).trans head11).trans (congrArg (fun h=>h+Int.ofNat (n*lambda)) source11)
  · intro i hi;rw [actual,←source11];exact (congrArg (fun x=>x.tape (11,small.heads 11+Int.ofNat i)) projection).trans (clock i hi)
  · rw [actual,←source11];exact (congrArg (fun x=>x.tape (11,small.heads 11+Int.ofNat (n*lambda))) projection).trans endClock
  · rw [actual];exact (parked 12 (by decide)).trans (congrFun nextHeads 12)
  · intro z;rw [actual];exact (outerEcho 12 (by decide) z).trans (source z)
  · dsimp [paid];omega
  · intro t ht impossible
    have noRight : ∀ j<texHierarchyPhysicalWholeClockPaidMaterial n,
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) j seed).state≠.inr (.inr 3):=by
      intro j hj eq
      have proj:=(texHierarchyPhysicalPrefixLiftRunMaterial (r:=1) texHierarchyPhysicalWholeClockTableMaterial seed j).1
      rw [localSeed] at proj
      exact rightFirst j hj ((congrArg (fun x=>x.state) proj).symm.trans eq)
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalInputClockGateMaterial c (2*n+2)
      (texHierarchyPhysicalWholeClockPaidMaterial n) (.inl (.inl (.inl (.inl (.inl 0))))) early hit
      (fun st=>st=.inr (.inr 3)) (fun j hj=>noRight j hj) t ht) ⟨.inr (.inr 3),impossible,rfl⟩
  · rw [actual,←source11]
    exact (congrArg (fun x=>x.tape (11,small.heads 11-1)) projection).trans homeClock

end TwoTapes.Physical.Preparation
