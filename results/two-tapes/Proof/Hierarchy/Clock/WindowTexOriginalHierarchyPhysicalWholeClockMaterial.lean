module
public import WindowTexOriginalHierarchyPhysicalClockReadyFromNMaterial
public import WindowTexOriginalHierarchyPhysicalClockSelectProductMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalWholeClockLeftControlMaterial:=TexHierarchyPhysicalClockJVHomeControlMaterial⊕TexHierarchyPhysicalClockReadyControlMaterial

def texHierarchyPhysicalWholeClockGateMaterial (st : TexHierarchyPhysicalWholeClockLeftControlMaterial) :
    Option (TexHierarchyPhysicalLambdaLoopControlMaterial⊕Fin 5) :=
  match st with
  | .inr (.inr (.inr q))=>if q=2 then some (.inl (.inl (.inl (.inl (.inl 0))))) else none
  | _=>none

def texHierarchyPhysicalWholeClockTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (TexHierarchyPhysicalWholeClockLeftControlMaterial⊕(TexHierarchyPhysicalLambdaLoopControlMaterial⊕Fin 5)) (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalClockReadyFromNTableMaterial
    texHierarchyPhysicalClockSelectProductTableMaterial texHierarchyPhysicalWholeClockGateMaterial

def texHierarchyPhysicalWholeClockPaidMaterial (n : Nat) : Nat :=
  texHierarchyPhysicalClockReadyFromNPaidMaterial n+1+texHierarchyPhysicalClockSelectProductPaidMaterial n

/-- Genuine full physical clock generation. Starting from the
one supplied unary n, the same fixed finite twelve-tape table
authors J=1+log₂(n), V=1+log₂(J), J², searches the least
positive integer λ with J²≤λ²V, then writes nλ marks and
its real right delimiter. No J,V,λ or supplied future marks. -/
theorem texHierarchyPhysicalWholeClockMaterial (n : Nat) (positive : 0<n)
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
    out.heads 1=c.heads 1 ∧ TexHierarchyPhysicalUnaryOperandMaterial out 1 (c.heads 1) lambda:=by
  intro lambda leftSeed out
  let T:=texHierarchyPhysicalClockReadyFromNTableMaterial
  let U:=texHierarchyPhysicalClockSelectProductTableMaterial
  let paid:=texHierarchyPhysicalClockReadyFromNPaidMaterial n
  let rightPaid:=texHierarchyPhysicalClockSelectProductPaidMaterial n
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid leftSeed
  let origin : Fin 6→Int:=fun i=>c.heads (Fin.castAdd 6 i)
  obtain ⟨done,frame,head6,tape6,head11,_tape11,first⟩:=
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
  obtain ⟨term,endHead,written,endMark,retained,templateHead,template⟩:=
    texHierarchyPhysicalClockSelectProductMaterial n origin next frame marks inputEnd
  let rightSeed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool):=
    ⟨(texHierarchyPhysicalLambdaSeedMaterial (texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) next)).state,next.heads,next.tape⟩
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) rightPaid (texHierarchyOrdinaryRetagMaterial Sum.inl rightSeed)
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalWholeClockGateMaterial leftSeed paid rightPaid
      (.inl (.inl (.inl (.inl (.inl 0))))) early hit
  have home : next.heads 11=c.heads 11:=head11
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];exact endHead.trans (congrArg (fun h=>h+Int.ofNat (n*lambda)) home)
  · intro i hi;rw [actual,←home];exact written i hi
  · rw [actual,←home];exact endMark
  · intro z;rw [actual];exact (retained z).trans (tape6 z)
  · rw [actual];exact templateHead
  · intro i hi;rw [actual];exact template.1 i hi
  · rw [actual];exact template.2.1
  · rw [actual];exact template.2.2

end TwoTapes.Physical.Preparation
