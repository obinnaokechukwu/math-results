module
public import WindowTexOriginalHierarchyPhysicalClockSelectProductMaterial
public import WindowTexOriginalHierarchyPhysicalLiftedUnaryProductProtectedMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial
public import WindowTexOriginalHierarchyPhysicalWholeClockMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalClockSelectProductFirstMaterial (n : Nat) (origin : Fin 6→Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n) 1 origin
      (texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) c))
    (input : ∀ i<n,c.tape (6,c.heads 6+Int.ofNat i)=some true)
    (delimiter : c.tape (6,c.heads 6+Int.ofNat n)=some false) :
    let seed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool):=
      ⟨(texHierarchyPhysicalLambdaSeedMaterial (texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) c)).state,c.heads,c.tape⟩
    ∀ t<texHierarchyPhysicalClockSelectProductPaidMaterial n,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockSelectProductTableMaterial)
        t (texHierarchyOrdinaryRetagMaterial Sum.inl seed)).state≠.inr 3 :=by
  intro seed t ht impossible
  let lambda:=texHierarchyClockLambdaMaterial n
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
  obtain ⟨_exterior,productFirst⟩:=texHierarchyPhysicalLiftedUnaryProductProtectedMaterial (6:Fin 12) 1 11 (by decide) (by decide) (by decide)
    n lambda next rfl marks inputEnd template templateEnd templateHome
  exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalClockSelectProductGateMaterial seed paid productPaid 0 early hit
    (fun st=>st=3) (fun j hj=>productFirst j hj) t ht) ⟨3,impossible,rfl⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalWholeClockFirstMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool)) (mode : c.state=0)
    (input : ∀ i<n,c.tape (6,c.heads 6+Int.ofNat i)=some true)
    (delimiter : c.tape (6,c.heads 6+Int.ofNat n)=some false)
    (homes : ∀ j : Fin 12,c.tape (j,c.heads j-1)=none)
    (emptyN : ∀ i : Nat,c.tape (7,c.heads 7+Int.ofNat i)=none)
    (emptyJ : ∀ i : Nat,c.tape (10,c.heads 10+Int.ofNat i)=none) :
    let _lambda:=texHierarchyClockLambdaMaterial n
    let leftSeed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl
      (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))
    ∀ t<texHierarchyPhysicalWholeClockPaidMaterial n,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWholeClockTableMaterial)
        t (texHierarchyOrdinaryRetagMaterial Sum.inl leftSeed)).state≠.inr (.inr 3) :=by
  intro _lambda leftSeed t ht impossible
  let T:=texHierarchyPhysicalClockReadyFromNTableMaterial
  let U:=texHierarchyPhysicalClockSelectProductTableMaterial
  let paid:=texHierarchyPhysicalClockReadyFromNPaidMaterial n
  let rightPaid:=texHierarchyPhysicalClockSelectProductPaidMaterial n
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid leftSeed
  let origin : Fin 6→Int:=fun i=>c.heads (Fin.castAdd 6 i)
  obtain ⟨done,frame,head6,tape6,_head11,_tape11,first⟩:=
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
  have rightFirst:=texHierarchyPhysicalClockSelectProductFirstMaterial n origin next frame marks inputEnd
  exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalWholeClockGateMaterial leftSeed paid rightPaid
    (.inl (.inl (.inl (.inl (.inl 0))))) early hit (fun st=>st=.inr 3) (fun j hj=>rightFirst j hj) t ht)
    ⟨.inr 3,impossible,rfl⟩

end TwoTapes.Physical.Preparation
