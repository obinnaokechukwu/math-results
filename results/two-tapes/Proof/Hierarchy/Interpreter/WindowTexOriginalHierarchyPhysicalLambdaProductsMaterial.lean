module
public import WindowTexOriginalHierarchyPhysicalProductHomeMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalLambdaProductsControlMaterial:=(Fin 5⊕Fin 4)⊕(Fin 5⊕Fin 4)

def texHierarchyPhysicalLambdaProductGateMaterial (st : Fin 5⊕Fin 4):Option (Fin 5⊕Fin 4):=
  if st=.inr 2 then some (.inl 0) else none

/-- Six literal tapes: two copies of the candidate lambda,
one square operand, one V template, one lambda²V result,
one preserved J² comparison operand. All products and returns
are the actual previously proved finite physical banks. -/
def texHierarchyPhysicalLambdaProductsTableMaterial :
    TexHierarchyOrdinaryTableMaterial 6 TexHierarchyPhysicalLambdaProductsControlMaterial (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyPhysicalProductHomeTableMaterial 0 1 2)
    (texHierarchyPhysicalProductHomeTableMaterial 2 3 4)
    texHierarchyPhysicalLambdaProductGateMaterial

/-- One actual positive candidate test's two physical products.
The square is produced by the first literal product and reset,
then that exact attained operand is multiplied by V and reset.
The separate J² tape remains entirely unchanged. -/
theorem texHierarchyPhysicalLambdaProductsMaterial (lambda V : Nat) (lp : 0<lambda) (vp : 0<V)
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
    (resultHome : c.tape (4,c.heads 4-1)=none):
    let firstPaid:=(lambda*(2*lambda+3)+1)+1+(lambda*lambda+2)
    let secondPaid:=((lambda*lambda)*(2*V+3)+1)+1+(lambda*lambda*V+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaProductsTableMaterial)
      (firstPaid+1+secondPaid)
      (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    out.state=.inr (.inr 2) ∧ out.heads 4=c.heads 4 ∧ out.heads 5=c.heads 5 ∧
    (∀ z,out.tape (5,z)=c.tape (5,z)) ∧
    (∀ j<lambda*lambda*V,out.tape (4,out.heads 4+Int.ofNat j)=some true) ∧
    out.tape (4,out.heads 4+Int.ofNat (lambda*lambda*V))=some false ∧ out.tape (4,out.heads 4-1)=none ∧
    (∀ j<firstPaid+1+secondPaid,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaProductsTableMaterial)
        j (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr (.inr 2)) :=by
  intro firstPaid secondPaid out
  let T:=texHierarchyPhysicalProductHomeTableMaterial (0:Fin 6) 1 2
  let U:=texHierarchyPhysicalProductHomeTableMaterial (2:Fin 6) 3 4
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) firstPaid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
  obtain ⟨done,_h0,_h1,_h2,_source0,_source1,square,squareEnd,_squareSentinel,parked,echo,first⟩:=
    texHierarchyPhysicalProductHomeMaterial (0:Fin 6) 1 2 (by decide) (by decide) (by decide)
      lambda lambda lp c mode left leftEnd right rightEnd rightHome squareHome
  have early : ∀ j<firstPaid,texHierarchyPhysicalLambdaProductGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state=none:=by
    intro j hj
    have absent : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j
        (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 2:=first j hj
    unfold texHierarchyPhysicalLambdaProductGateMaterial
    rw [ite_eq_right absent]
  have hit : texHierarchyPhysicalLambdaProductGateMaterial mid.state=some (.inl 0):=by
    have exactDone : mid.state=.inr 2:=done
    rw [exactDone]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have secondFactor : ∀ j<V,next.tape (3,next.heads 3+Int.ofNat j)=some true:=by
    intro j hj
    have h : next.heads 3=c.heads 3:=parked 3 (by decide) (by decide) (by decide)
    rw [h]
    exact (echo 3 (by decide) (by decide) (by decide) _).trans (factor j hj)
  have secondEnd : next.tape (3,next.heads 3+Int.ofNat V)=some false:=by
    have h : next.heads 3=c.heads 3:=parked 3 (by decide) (by decide) (by decide)
    rw [h]
    exact (echo 3 (by decide) (by decide) (by decide) _).trans factorEnd
  have secondHome : next.tape (3,next.heads 3-1)=none:=by
    have h : next.heads 3=c.heads 3:=parked 3 (by decide) (by decide) (by decide)
    rw [h]
    exact (echo 3 (by decide) (by decide) (by decide) _).trans factorHome
  have outputSentinel : next.tape (4,next.heads 4-1)=none:=by
    have h : next.heads 4=c.heads 4:=parked 4 (by decide) (by decide) (by decide)
    rw [h]
    exact (echo 4 (by decide) (by decide) (by decide) _).trans resultHome
  obtain ⟨endMode,_end2,_end3,end4,_old2,_old3,product,productEnd,productHome,endParked,endEcho,endFirst⟩:=
    texHierarchyPhysicalProductHomeMaterial (2:Fin 6) 3 4 (by decide) (by decide) (by decide)
      (lambda*lambda) V vp next rfl square squareEnd secondFactor secondEnd secondHome outputSentinel
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) secondPaid (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalLambdaProductGateMaterial
      (texHierarchyOrdinaryRetagMaterial Sum.inl c) firstPaid secondPaid (.inl 0) early hit
  rw [actual]
  refine ⟨congrArg Sum.inr endMode,end4.trans (parked 4 (by decide) (by decide) (by decide)),?_,?_,product,productEnd,productHome,?_⟩
  · exact (endParked 5 (by decide) (by decide) (by decide)).trans (parked 5 (by decide) (by decide) (by decide))
  · intro z
    exact (endEcho 5 (by decide) (by decide) (by decide) z).trans (echo 5 (by decide) (by decide) (by decide) z)
  · intro j hj
    by_cases prior : j≤firstPaid
    · have old:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalLambdaProductGateMaterial
        (texHierarchyOrdinaryRetagMaterial Sum.inl c) j (fun i hi=>early i (by omega))
      change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalLambdaProductGateMaterial))
        j (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr (.inr 2)
      rw [old]
      exact Sum.inl_ne_inr
    · let u:=j-(firstPaid+1)
      have count : j=firstPaid+1+u:=by dsimp [u];omega
      have short : u<secondPaid:=by dsimp [u];omega
      have later:=texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalLambdaProductGateMaterial
        (texHierarchyOrdinaryRetagMaterial Sum.inl c) firstPaid u (.inl 0) early hit
      change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalLambdaProductGateMaterial))
        j (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr (.inr 2)
      rw [count,later]
      intro impossible
      exact endFirst u short (Sum.inr.inj impossible)

end TwoTapes.Physical.Preparation
