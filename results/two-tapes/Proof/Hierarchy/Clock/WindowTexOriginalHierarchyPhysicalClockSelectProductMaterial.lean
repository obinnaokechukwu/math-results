module
public import WindowTexOriginalHierarchyPhysicalLambdaSelectorFirstMaterial
public import WindowTexOriginalHierarchyPhysicalPrefixLiftMaterial
public import WindowTexOriginalHierarchyPhysicalLiftedUnaryProductMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalClockSelectProductGateMaterial (st : TexHierarchyPhysicalLambdaLoopControlMaterial) : Option (Fin 5) :=
  match st with
  | .inl (.inr q) => if q=1 then some 0 else none
  | _ => none

def texHierarchyPhysicalClockSelectProductTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (TexHierarchyPhysicalLambdaLoopControlMaterial⊕Fin 5) (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyPhysicalPrefixLiftTableMaterial (r:=6) texHierarchyPhysicalLambdaLoopTableMaterial)
    (texHierarchyThreeHeadLiftTableMaterial (6:Fin 12) 1 11 texHierarchyPhysicalUnaryClockCopyTableMaterial)
    texHierarchyPhysicalClockSelectProductGateMaterial

def texHierarchyPhysicalClockSelectProductPaidMaterial (n : Nat) : Nat :=
  texHierarchyPhysicalLambdaSearchPaidMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n)
    (texHierarchyClockJMaterial n-1) 1 + 1 + (n*(2*texHierarchyClockLambdaMaterial n+3)+1)

/-- On the attained physical twelve-tape ready frame,
the fixed cyclic six-tape selector searches to its actual
first successful λ. Its other tapes, including the original
n tape, remain untouched. That attained actual λ template
is then multiplied with n by the literal physical copy bank,
with the unique real seam tick counted. -/
theorem texHierarchyPhysicalClockSelectProductMaterial (n : Nat) (origin : Fin 6→Int)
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
    out.heads 1=origin 1 ∧ TexHierarchyPhysicalUnaryOperandMaterial out 1 (origin 1) lambda :=by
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
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];exact endHead.trans (congrArg (fun h=>h+Int.ofNat (n*lambda)) h11)
  · intro i hi;rw [actual,←h11];exact written i hi
  · rw [actual,←h11];exact endMark
  · intro z;rw [actual];exact (sourceEcho z).trans (e6 z)
  · rw [actual];exact templateHead.trans h1
  · intro i hi;rw [actual,←h1];exact (templateEcho _).trans (template i hi)
  · rw [actual,←h1];exact (templateEcho _).trans templateEnd
  · rw [actual,←h1];exact (templateEcho _).trans templateHome

end TwoTapes.Physical.Preparation
