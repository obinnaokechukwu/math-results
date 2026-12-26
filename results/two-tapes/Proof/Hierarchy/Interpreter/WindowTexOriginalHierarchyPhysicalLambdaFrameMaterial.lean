module
public import WindowTexOriginalHierarchyPhysicalLambdaLoopMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual physical unary operand chart at an explicitly known
address; a left blank is independent of the unary zero delimiter. -/
def TexHierarchyPhysicalUnaryOperandMaterial {p : Nat} {Q : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q (Option Bool)) (head : Fin p) (start : Int) (n : Nat):Prop:=
  (∀ j<n,c.tape (head,start+Int.ofNat j)=some true) ∧
  c.tape (head,start+Int.ofNat n)=some false ∧ c.tape (head,start-1)=none

/-- The actual ready frame for a positive integer candidate.
Both copies of lambda, the true V and J² templates, and all
six head origins are present. Only independent blank sentinels
are required on the overwritten square/product scratch tapes;
stale cells to their right are irrelevant because the actual
product writes a fresh delimiter. -/
structure TexHierarchyPhysicalLambdaFrameMaterial (J V lambda : Nat) (origin : Fin 6→Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool)):Prop where
  mode : c.state=0
  heads : c.heads=origin
  left : TexHierarchyPhysicalUnaryOperandMaterial c 0 (origin 0) lambda
  right : TexHierarchyPhysicalUnaryOperandMaterial c 1 (origin 1) lambda
  squareHome : c.tape (2,origin 2-1)=none
  factor : TexHierarchyPhysicalUnaryOperandMaterial c 3 (origin 3) V
  resultHome : c.tape (4,origin 4-1)=none
  target : TexHierarchyPhysicalUnaryOperandMaterial c 5 (origin 5) (J*J)

def texHierarchyPhysicalLambdaTrialPaidMaterial (J V lambda : Nat):Nat:=
  let firstPaid:=(lambda*(2*lambda+3)+1)+1+(lambda*lambda+2)
  let secondPaid:=((lambda*lambda)*(2*V+3)+1)+1+(lambda*lambda*V+2)
  firstPaid+1+secondPaid+1+(min (J*J) (lambda*lambda*V)+1)

def texHierarchyPhysicalLambdaRecoveryPaidMaterial (J V lambda : Nat):Nat:=
  let r:=min (J*J) (lambda*lambda*V)
  let incPaid:=(2+1+(lambda+1+2))+1+(lambda+1+1+(2+1+(lambda+1+2)))
  let resetPaid:=lambda*lambda+2+1+(r+2+1+(r+2))
  incPaid+1+resetPaid

def texHierarchyPhysicalLambdaSeedMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool)):
    TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool):=
  texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl
    (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))

/-- All physical trial observations for the genuine ready
frame, on the same measured six-tape literal trial. This is
the actual input to the selector's success or recovery route. -/
theorem texHierarchyPhysicalLambdaFrameTrialMaterial (J V lambda : Nat) (lp : 0<lambda) (vp : 0<V)
    (origin : Fin 6→Int) (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial J V lambda origin c):
    let paid:=texHierarchyPhysicalLambdaTrialPaidMaterial J V lambda
    let seed : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaTrialControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaTrialTableMaterial) paid seed
    let r:=min (J*J) (lambda*lambda*V)
    out.state=.inr (if J*J≤lambda*lambda*V then 1 else 2) ∧
    out.heads 0=origin 0+Int.ofNat lambda ∧ out.heads 1=origin 1 ∧
    out.heads 2=origin 2+Int.ofNat (lambda*lambda) ∧ out.heads 3=origin 3 ∧
    out.heads 4=origin 4+Int.ofNat r ∧ out.heads 5=origin 5+Int.ofNat r ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧ (∀ z,out.tape (1,z)=c.tape (1,z)) ∧
    (∀ z,out.tape (3,z)=c.tape (3,z)) ∧ (∀ z,out.tape (5,z)=c.tape (5,z)) ∧
    (∀ j<lambda*lambda,out.tape (2,origin 2+Int.ofNat j)=some true) ∧ out.tape (2,origin 2-1)=none ∧
    (∀ j<lambda*lambda*V,out.tape (4,origin 4+Int.ofNat j)=some true) ∧ out.tape (4,origin 4-1)=none ∧
    (∀ j<paid,∀ st : Fin 4,(st=1∨st=2) →
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaTrialTableMaterial) j seed).state≠.inr st) :=by
  intro paid seed out r
  have left : ∀ j<lambda,c.tape (0,c.heads 0+Int.ofNat j)=some true:=by rw [frame.heads];exact frame.left.1
  have leftEnd : c.tape (0,c.heads 0+Int.ofNat lambda)=some false:=by rw [frame.heads];exact frame.left.2.1
  have right : ∀ j<lambda,c.tape (1,c.heads 1+Int.ofNat j)=some true:=by rw [frame.heads];exact frame.right.1
  have rightEnd : c.tape (1,c.heads 1+Int.ofNat lambda)=some false:=by rw [frame.heads];exact frame.right.2.1
  have rightHome : c.tape (1,c.heads 1-1)=none:=by rw [frame.heads];exact frame.right.2.2
  have squareHome : c.tape (2,c.heads 2-1)=none:=by rw [frame.heads];exact frame.squareHome
  have factor : ∀ j<V,c.tape (3,c.heads 3+Int.ofNat j)=some true:=by rw [frame.heads];exact frame.factor.1
  have factorEnd : c.tape (3,c.heads 3+Int.ofNat V)=some false:=by rw [frame.heads];exact frame.factor.2.1
  have factorHome : c.tape (3,c.heads 3-1)=none:=by rw [frame.heads];exact frame.factor.2.2
  have resultHome : c.tape (4,c.heads 4-1)=none:=by rw [frame.heads];exact frame.resultHome
  have target : ∀ j<J*J,c.tape (5,c.heads 5+Int.ofNat j)=some true:=by rw [frame.heads];exact frame.target.1
  have targetEnd : c.tape (5,c.heads 5+Int.ofNat (J*J))=some false:=by rw [frame.heads];exact frame.target.2.1
  obtain ⟨done,h4,h5,tape5,product,_productEnd,h0,h1,h2,h3,tape0,tape1,tape3,square,_squareEnd,squareSentinel,productSentinel,first⟩:=
    texHierarchyPhysicalLambdaTrialCustodyMaterial J V lambda lp vp c frame.mode left leftEnd right rightEnd rightHome squareHome
      factor factorEnd factorHome resultHome target targetEnd
  rw [frame.heads] at h0 h1 h2 h3 h4 h5 square squareSentinel product productSentinel
  exact ⟨done,h0,h1,h2,h3,h4,h5,tape0,tape1,tape3,tape5,square,squareSentinel,product,productSentinel,first⟩

end TwoTapes.Physical.Preparation
