module
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A true integer candidate success is the real measured
terminal of the cyclic physical selector, with the actual
candidate unary template still present at its original head.
It does not perform a recovery or a later candidate test. -/
theorem texHierarchyPhysicalLambdaLoopSuccessMaterial (J V lambda : Nat) (lp : 0<lambda) (vp : 0<V)
    (origin : Fin 6→Int) (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial J V lambda origin c)
    (good : J*J≤lambda*lambda*V):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
      (texHierarchyPhysicalLambdaTrialPaidMaterial J V lambda) (texHierarchyPhysicalLambdaSeedMaterial c)
    out.state=.inl (.inr 1) ∧ out.heads 1=origin 1 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 1 (origin 1) lambda :=by
  intro out
  let T:=texHierarchyPhysicalLambdaTrialTableMaterial
  let U:=texHierarchyPhysicalLambdaRecoveryTableMaterial
  let paid:=texHierarchyPhysicalLambdaTrialPaidMaterial J V lambda
  let seed : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaTrialControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
  obtain ⟨done,_h0,h1,_h2,_h3,_h4,_h5,_tape0,tape1,_tape3,_tape5,_square,_squareHome,_product,_productHome,first⟩:=
    texHierarchyPhysicalLambdaFrameTrialMaterial J V lambda lp vp origin c frame
  have early : ∀ j<paid,texHierarchyPhysicalLambdaLoopRejectGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j seed).state=none:=by
    intro j hj
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j seed).state
    have absent : st≠.inr 2:=first j hj 2 (Or.inr rfl)
    change texHierarchyPhysicalLambdaLoopRejectGateMaterial st=none
    cases state : st with
    | inl _=>rfl
    | inr q=>
      have neq : q≠2:=by intro equal;exact absent (by rw [state,equal])
      simp [texHierarchyPhysicalLambdaLoopRejectGateMaterial,neq]
  have noReset : ∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial)
      t (texHierarchyPhysicalLambdaSeedMaterial c)).state≠.inr (.inr (.inr (.inr 2))):=by
    intro t ht
    have prior:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial seed t
      (fun j hj=>early j (Nat.lt_trans hj ht))
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl seed)).state≠_
    rw [prior]
    exact Sum.inl_ne_inr
  have same : out=texHierarchyOrdinaryRetagMaterial Sum.inl
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid seed):=by
    calc
      _=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial)
          paid (texHierarchyPhysicalLambdaSeedMaterial c):=texHierarchyPhysicalLambdaLoopPrefixMaterial _ paid noReset
      _=_:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial seed paid early
  rw [same]
  refine ⟨?_,h1,?_,?_,?_⟩
  · have exactDone : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid seed).state=.inr (if J*J≤lambda*lambda*V then 1 else 2):=done
    change Sum.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid seed).state=_
    rw [exactDone,ite_eq_left good]
  · intro j hj
    exact (tape1 _).trans (frame.right.1 j hj)
  · exact (tape1 _).trans frame.right.2.1
  · exact (tape1 _).trans frame.right.2.2

/-- A rejected physical candidate consumes its actual products
and compare, executes the real recovery (two increments and
bounded head returns), then executes the one real loop restart
row. The next genuine attained frame is for lambda+1, with the
same V, J² and six origin addresses. No future candidate run
is supplied as a premise. -/
theorem texHierarchyPhysicalLambdaLoopRejectMaterial (J V lambda : Nat) (lp : 0<lambda) (vp : 0<V)
    (origin : Fin 6→Int) (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial J V lambda origin c)
    (bad : ¬J*J≤lambda*lambda*V):
    let paid:=texHierarchyPhysicalLambdaTrialPaidMaterial J V lambda+1+texHierarchyPhysicalLambdaRecoveryPaidMaterial J V lambda+1
    let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
      paid (texHierarchyPhysicalLambdaSeedMaterial c)
    ∃ next : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool),
      reached=texHierarchyPhysicalLambdaSeedMaterial next ∧ TexHierarchyPhysicalLambdaFrameMaterial J V (lambda+1) origin next :=by
  intro paid reached
  let T:=texHierarchyPhysicalLambdaTrialTableMaterial
  let U:=texHierarchyPhysicalLambdaRecoveryTableMaterial
  let trialPaid:=texHierarchyPhysicalLambdaTrialPaidMaterial J V lambda
  let recoverPaid:=texHierarchyPhysicalLambdaRecoveryPaidMaterial J V lambda
  let seed : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaTrialControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) trialPaid seed
  let r:=min (J*J) (lambda*lambda*V)
  obtain ⟨done,h0,h1,h2,h3,h4,h5,tape0,tape1,tape3,tape5,square,squareHome,product,productHome,first⟩:=
    texHierarchyPhysicalLambdaFrameTrialMaterial J V lambda lp vp origin c frame
  have early : ∀ j<trialPaid,texHierarchyPhysicalLambdaLoopRejectGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j seed).state=none:=by
    intro j hj
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j seed).state
    have absent : st≠.inr 2:=first j hj 2 (Or.inr rfl)
    change texHierarchyPhysicalLambdaLoopRejectGateMaterial st=none
    cases state : st with
    | inl _=>rfl
    | inr q=>
      have neq : q≠2:=by intro equal;exact absent (by rw [state,equal])
      simp [texHierarchyPhysicalLambdaLoopRejectGateMaterial,neq]
  have hit : texHierarchyPhysicalLambdaLoopRejectGateMaterial mid.state=some (.inl (.inl (.inl 0))):=by
    have state : mid.state=.inr (if J*J≤lambda*lambda*V then 1 else 2):=done
    rw [state,ite_eq_right bad]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have left0 : ∀ j<lambda,next.tape (0,origin 0+Int.ofNat j)=some true:=fun j hj=>(tape0 _).trans (frame.left.1 j hj)
  have end0 : next.tape (0,next.heads 0)=some false:=by
    have head : next.heads 0=origin 0+Int.ofNat lambda:=h0
    rw [head]
    exact (tape0 _).trans frame.left.2.1
  have home0 : next.tape (0,origin 0-1)=none:=(tape0 _).trans frame.left.2.2
  have left1 : ∀ j<lambda,next.tape (1,origin 1+Int.ofNat j)=some true:=fun j hj=>(tape1 _).trans (frame.right.1 j hj)
  have end1 : next.tape (1,origin 1+Int.ofNat lambda)=some false:=(tape1 _).trans frame.right.2.1
  have home1 : next.tape (1,origin 1-1)=none:=(tape1 _).trans frame.right.2.2
  have marks4 : ∀ j<r,next.tape (4,origin 4+Int.ofNat j)=some true:=fun j hj=>product j (Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _))
  have marks5 : ∀ j<r,next.tape (5,origin 5+Int.ofNat j)=some true:=fun j hj=>
    (tape5 _).trans (frame.target.1 j (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)))
  have home5 : next.tape (5,origin 5-1)=none:=(tape5 _).trans frame.target.2.2
  obtain ⟨recoverDone,recoverHeads,inc0,incEnd0,incHome0,inc1,incEnd1,incHome1,recoverEcho,recoverFirst⟩:=
    texHierarchyPhysicalLambdaRecoveryMaterial lambda r origin next rfl h0 h1 h2 h3 h4 h5
      left0 end0 home0 left1 end1 home1 square squareHome marks4 productHome marks5 home5
  let recoverySeed : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaRecoveryControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next))
  let localOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) recoverPaid recoverySeed
  have round : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial)
      (trialPaid+1+recoverPaid) (texHierarchyPhysicalLambdaSeedMaterial c)=texHierarchyOrdinaryRetagMaterial Sum.inr localOut:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial seed trialPaid recoverPaid
      (.inl (.inl (.inl 0))) early hit
  have roundDone : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial)
      (trialPaid+1+recoverPaid) (texHierarchyPhysicalLambdaSeedMaterial c)).state=.inr (.inr (.inr (.inr 2))):=by
    rw [round]
    exact congrArg Sum.inr recoverDone
  have noReset : ∀ t<trialPaid+1+recoverPaid,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial) t
      (texHierarchyPhysicalLambdaSeedMaterial c)).state≠.inr (.inr (.inr (.inr 2))):=by
    intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial seed trialPaid recoverPaid
      (.inl (.inl (.inl 0))) early hit (fun st=>st=.inr (.inr (.inr 2))) (fun j hj=>recoverFirst j hj) t ht)
      ⟨.inr (.inr (.inr 2)),impossible,rfl⟩
  have reset:=texHierarchyPhysicalLambdaLoopRecoveredCutMaterial (texHierarchyPhysicalLambdaSeedMaterial c) (trialPaid+1+recoverPaid) noReset roundDone
  let following : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool):=⟨0,localOut.heads,localOut.tape⟩
  have actual : reached=texHierarchyPhysicalLambdaSeedMaterial following:=by
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
      (trialPaid+1+recoverPaid+1) (texHierarchyPhysicalLambdaSeedMaterial c)=_
    rw [reset,round]
    rfl
  have nextEcho (i : Fin 6) (a : i≠0) (b : i≠1) (z : Int) :
      following.tape (i,z)=next.tape (i,z):=recoverEcho i a b z
  have nextFactor : TexHierarchyPhysicalUnaryOperandMaterial following 3 (origin 3) V:=by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      exact (nextEcho 3 (by decide) (by decide) _).trans ((tape3 _).trans (frame.factor.1 j hj))
    · exact (nextEcho 3 (by decide) (by decide) _).trans ((tape3 _).trans frame.factor.2.1)
    · exact (nextEcho 3 (by decide) (by decide) _).trans ((tape3 _).trans frame.factor.2.2)
  have nextTarget : TexHierarchyPhysicalUnaryOperandMaterial following 5 (origin 5) (J*J):=by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      exact (nextEcho 5 (by decide) (by decide) _).trans ((tape5 _).trans (frame.target.1 j hj))
    · exact (nextEcho 5 (by decide) (by decide) _).trans ((tape5 _).trans frame.target.2.1)
    · exact (nextEcho 5 (by decide) (by decide) _).trans ((tape5 _).trans frame.target.2.2)
  exact ⟨following,actual,⟨rfl,recoverHeads,⟨inc0,incEnd0,incHome0⟩,⟨inc1,incEnd1,incHome1⟩,
    (nextEcho 2 (by decide) (by decide) _).trans squareHome,nextFactor,
    (nextEcho 4 (by decide) (by decide) _).trans productHome,nextTarget⟩⟩

end TwoTapes.Physical.Preparation
