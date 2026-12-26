module
public import WindowTexOriginalHierarchyPhysicalLambdaTrialMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaProductsCustodyMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalLambdaTrialCustodyMaterial (J V lambda : Nat) (lp : 0<lambda) (vp : 0<V)
    (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool))
    (mode : c.state=0)
    (left : ∀ j<lambda,c.tape (0,c.heads 0+Int.ofNat j)=some true)
    (leftEnd : c.tape (0,c.heads 0+Int.ofNat lambda)=some false)
    (right : ∀ j<lambda,c.tape (1,c.heads 1+Int.ofNat j)=some true)
    (rightEnd : c.tape (1,c.heads 1+Int.ofNat lambda)=some false)
    (rightHome : c.tape (1,c.heads 1-1)=none)
    (squareHome : c.tape (2,c.heads 2-1)=none)
    (factor : ∀ j<V,c.tape (3,c.heads 3+Int.ofNat j)=some true)
    (factorEnd : c.tape (3,c.heads 3+Int.ofNat V)=some false)
    (factorHome : c.tape (3,c.heads 3-1)=none)
    (resultHome : c.tape (4,c.heads 4-1)=none)
    (target : ∀ j<J*J,c.tape (5,c.heads 5+Int.ofNat j)=some true)
    (targetEnd : c.tape (5,c.heads 5+Int.ofNat (J*J))=some false):
    let firstPaid:=(lambda*(2*lambda+3)+1)+1+(lambda*lambda+2)
    let secondPaid:=((lambda*lambda)*(2*V+3)+1)+1+(lambda*lambda*V+2)
    let productPaid:=firstPaid+1+secondPaid
    let comparePaid:=min (J*J) (lambda*lambda*V)+1
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl
      (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaTrialTableMaterial)
      (productPaid+1+comparePaid) seed
    out.state=.inr (if J*J≤lambda*lambda*V then 1 else 2) ∧
    out.heads 4=c.heads 4+Int.ofNat (min (J*J) (lambda*lambda*V)) ∧
    out.heads 5=c.heads 5+Int.ofNat (min (J*J) (lambda*lambda*V)) ∧
    (∀ z,out.tape (5,z)=c.tape (5,z)) ∧
    (∀ j<lambda*lambda*V,out.tape (4,c.heads 4+Int.ofNat j)=some true) ∧
    out.tape (4,c.heads 4+Int.ofNat (lambda*lambda*V))=some false ∧
    out.heads 0=c.heads 0+Int.ofNat lambda ∧ out.heads 1=c.heads 1 ∧
    out.heads 2=c.heads 2+Int.ofNat (lambda*lambda) ∧ out.heads 3=c.heads 3 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧ (∀ z,out.tape (1,z)=c.tape (1,z)) ∧
    (∀ z,out.tape (3,z)=c.tape (3,z)) ∧
    (∀ j<lambda*lambda,out.tape (2,c.heads 2+Int.ofNat j)=some true) ∧
    out.tape (2,c.heads 2+Int.ofNat (lambda*lambda))=some false ∧ out.tape (2,c.heads 2-1)=none ∧
    out.tape (4,c.heads 4-1)=none ∧
    (∀ j<productPaid+1+comparePaid,∀ t : Fin 4,(t=1∨t=2) →
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaTrialTableMaterial) j seed).state≠.inr t) :=by
  intro firstPaid secondPaid productPaid comparePaid seed out
  let T:=texHierarchyPhysicalLambdaProductsTableMaterial
  let U:=texHierarchyTwoHeadLiftTableMaterial (5:Fin 6) 4 texHierarchyPhysicalUnaryLECompareTableMaterial
  let rawSeed : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaProductsControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) productPaid rawSeed
  obtain ⟨done,h4,h5,echo5,marks,delimiter,sentinel,first,h0,h1,h2,h3,echo0,echo1,echo3,square,squareEnd,squareHomeAfter⟩:=texHierarchyPhysicalLambdaProductsCustodyMaterial
    lambda V lp vp c mode left leftEnd right rightEnd rightHome squareHome factor factorEnd factorHome resultHome
  have early : ∀ j<productPaid,texHierarchyPhysicalLambdaTrialGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j rawSeed).state=none:=by
    intro j hj
    have absent : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j rawSeed).state≠.inr (.inr 2):=first j hj
    unfold texHierarchyPhysicalLambdaTrialGateMaterial
    rw [ite_eq_right absent]
  have hit : texHierarchyPhysicalLambdaTrialGateMaterial mid.state=some 0:=by
    have doneExact : mid.state=.inr (.inr 2):=done
    rw [doneExact]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have leftChart : ∀ j<J*J,next.tape (5,next.heads 5+Int.ofNat j)=some true:=by
    intro j hj
    have headExact : next.heads 5=c.heads 5:=h5
    rw [headExact]
    exact (echo5 _).trans (target j hj)
  have leftDelimiter : next.tape (5,next.heads 5+Int.ofNat (J*J))=some false:=by
    have headExact : next.heads 5=c.heads 5:=h5
    rw [headExact]
    exact (echo5 _).trans targetEnd
  obtain ⟨verdict,head5,head4,parked,echo,live⟩:=texHierarchyPhysicalLiftedUnaryLEMaterial (5:Fin 6) 4 (by decide)
    (J*J) (lambda*lambda*V) next rfl leftChart leftDelimiter marks delimiter
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) comparePaid next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalLambdaTrialGateMaterial rawSeed productPaid comparePaid 0 early hit
  rw [actual]
  refine ⟨congrArg Sum.inr verdict,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) comparePaid next).heads 4=_
    rw [head4]
    exact congrArg (fun z=>z+Int.ofNat (min (J*J) (lambda*lambda*V))) h4
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) comparePaid next).heads 5=_
    rw [head5]
    exact congrArg (fun z=>z+Int.ofNat (min (J*J) (lambda*lambda*V))) h5
  · intro z
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) comparePaid next).tape (5,z)=_
    rw [echo]
    exact echo5 z
  · intro j hj
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) comparePaid next).tape (4,c.heads 4+Int.ofNat j)=_
    rw [echo]
    have headExact : next.heads 4=c.heads 4:=h4
    have mark : next.tape (4,next.heads 4+Int.ofNat j)=some true:=marks j hj
    rw [headExact] at mark
    exact mark
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) comparePaid next).tape (4,c.heads 4+Int.ofNat (lambda*lambda*V))=_
    rw [echo]
    have headExact : next.heads 4=c.heads 4:=h4
    have last : next.tape (4,next.heads 4+Int.ofNat (lambda*lambda*V))=some false:=delimiter
    rw [headExact] at last
    exact last

  · exact (parked 0 (by decide) (by decide)).trans h0
  · exact (parked 1 (by decide) (by decide)).trans h1
  · exact (parked 2 (by decide) (by decide)).trans h2
  · exact (parked 3 (by decide) (by decide)).trans h3
  · intro z
    exact (congrFun echo (0,z)).trans (echo0 z)
  · intro z
    exact (congrFun echo (1,z)).trans (echo1 z)
  · intro z
    exact (congrFun echo (3,z)).trans (echo3 z)
  · intro j hj
    exact (congrFun echo (2,c.heads 2+Int.ofNat j)).trans (square j hj)
  · exact (congrFun echo (2,c.heads 2+Int.ofNat (lambda*lambda))).trans squareEnd
  · exact (congrFun echo (2,c.heads 2-1)).trans squareHomeAfter
  · have headExact : next.heads 4=c.heads 4:=h4
    have blank : next.tape (4,next.heads 4-1)=none:=sentinel
    rw [headExact] at blank
    exact (congrFun echo (4,c.heads 4-1)).trans blank
  · intro j hj t terminal premature
    let bad : Fin 4→Prop:=fun st=>st=1∨st=2
    have noRight : ∀ v<comparePaid,¬bad (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) v next).state:=by
      intro v hv impossible
      have zero : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) v next).state=0:=live v hv
      rcases impossible with one|two
      · exact (by decide : (0:Fin 4)≠1) (zero.symm.trans one)
      · exact (by decide : (0:Fin 4)≠2) (zero.symm.trans two)
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalLambdaTrialGateMaterial rawSeed productPaid comparePaid 0
      early hit bad noRight j hj) ⟨t,premature,terminal⟩

end TwoTapes.Physical.Preparation
