module
public import WindowTexOriginalHierarchyPhysicalLambdaLoopFrameMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalHierarchyPhysicalLambdaSelectorMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalLambdaLoopTrialFirstMaterial (J V lambda : Nat) (lp : 0<lambda) (vp : 0<V)
    (origin : Fin 6→Int) (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial J V lambda origin c)
    :
    ∀ t<texHierarchyPhysicalLambdaTrialPaidMaterial J V lambda,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
        t (texHierarchyPhysicalLambdaSeedMaterial c)).state≠.inl (.inr 1) :=by
  intro t ht impossible
  let T:=texHierarchyPhysicalLambdaTrialTableMaterial
  let U:=texHierarchyPhysicalLambdaRecoveryTableMaterial
  let paid:=texHierarchyPhysicalLambdaTrialPaidMaterial J V lambda
  let seed : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaTrialControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
  obtain ⟨_done,_h0,_h1,_h2,_h3,_h4,_h5,_tape0,_tape1,_tape3,_tape5,_square,_squareHome,_product,_productHome,first⟩:=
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
  have same : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
      t (texHierarchyPhysicalLambdaSeedMaterial c)=texHierarchyOrdinaryRetagMaterial Sum.inl
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed):=by
    calc
      _=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial)
          t (texHierarchyPhysicalLambdaSeedMaterial c):=texHierarchyPhysicalLambdaLoopPrefixMaterial _ t (fun j hj=>noReset j (Nat.lt_trans hj ht))
      _=_:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial seed t
        (fun j hj=>early j (Nat.lt_trans hj ht))
  rw [same] at impossible
  exact first t ht 1 (Or.inl rfl) (Sum.inl.inj impossible)

theorem texHierarchyPhysicalLambdaLoopRejectFirstMaterial (J V lambda : Nat) (lp : 0<lambda) (vp : 0<V)
    (origin : Fin 6→Int) (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial J V lambda origin c)
    (bad : ¬J*J≤lambda*lambda*V):
    ∀ t<texHierarchyPhysicalLambdaTrialPaidMaterial J V lambda+1+texHierarchyPhysicalLambdaRecoveryPaidMaterial J V lambda+1,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
        t (texHierarchyPhysicalLambdaSeedMaterial c)).state≠.inl (.inr 1) :=by
  intro t ht impossible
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
  obtain ⟨recoverDone,_recoverHeads,_inc0,_incEnd0,_incHome0,_inc1,_incEnd1,_incHome1,_recoverEcho,recoverFirst⟩:=
    texHierarchyPhysicalLambdaRecoveryMaterial lambda r origin next rfl h0 h1 h2 h3 h4 h5
      left0 end0 home0 left1 end1 home1 square squareHome marks4 productHome marks5 home5
  let recoverySeed : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaRecoveryControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next))
  let localOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) recoverPaid recoverySeed
  have round : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial)
      (trialPaid+1+recoverPaid) (texHierarchyPhysicalLambdaSeedMaterial c)=texHierarchyOrdinaryRetagMaterial Sum.inr localOut:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial seed trialPaid recoverPaid
      (.inl (.inl (.inl 0))) early hit
  have _roundDone : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial)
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
  have within : t≤trialPaid+1+recoverPaid:=by dsimp [trialPaid,recoverPaid] at *;omega
  have same : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
      t (texHierarchyPhysicalLambdaSeedMaterial c)=texHierarchyPrimitiveRunMaterial
        (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial) t (texHierarchyPhysicalLambdaSeedMaterial c):=
    texHierarchyPhysicalLambdaLoopPrefixMaterial _ t (fun j hj=>noReset j (Nat.lt_of_lt_of_le hj within))
  rw [same] at impossible
  change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial)) t
    (texHierarchyOrdinaryRetagMaterial Sum.inl seed)).state=.inl (.inr 1) at impossible
  by_cases prior : t<trialPaid
  · have left:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial seed t
      (fun j hj=>early j (Nat.lt_trans hj prior))
    rw [left] at impossible
    exact first t prior 1 (Or.inl rfl) (Sum.inl.inj impossible)
  · by_cases atCut : t=trialPaid
    · subst t
      have left:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial seed trialPaid early
      rw [left] at impossible
      have endState : mid.state=.inr 2:=by
        have state : mid.state=.inr (if J*J≤lambda*lambda*V then 1 else 2):=done
        rw [state,ite_eq_right bad]
      have mistaken : mid.state=.inr 1:=Sum.inl.inj impossible
      rw [endState] at mistaken
      exact (by decide : (2:Fin 4)≠1) (Sum.inr.inj mistaken)
    · let j:=t-(trialPaid+1)
      have clock : t=trialPaid+1+j:=by dsimp [j];omega
      have right:=texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalLambdaLoopRejectGateMaterial seed trialPaid j
        (.inl (.inl (.inl 0))) early hit
      rw [clock,right] at impossible
      exact Sum.inr_ne_inl impossible

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Strict first-success property on the actual finite candidate search;
a genuine accepting state cannot occur in any rejected cycle,
or in the strict prefixes of its successful cycle. -/
theorem texHierarchyPhysicalLambdaSearchFirstMaterial (J V fuel start : Nat)
    (sp : 0<start) (vp : 0<V) (last : TexHierarchyLambdaGoodMaterial J V (start+fuel))
    (origin : Fin 6→Int) (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial J V start origin c) :
    ∀ t<texHierarchyPhysicalLambdaSearchPaidMaterial J V fuel start,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
        t (texHierarchyPhysicalLambdaSeedMaterial c)).state≠.inl (.inr 1) :=by
  induction fuel generalizing start c with
  | zero=>
    exact texHierarchyPhysicalLambdaLoopTrialFirstMaterial J V start sp vp origin c frame
  | succ fuel ih=>
    intro t ht
    by_cases good : TexHierarchyLambdaGoodMaterial J V start
    · have prior : t<texHierarchyPhysicalLambdaTrialPaidMaterial J V start:=by
        simpa [texHierarchyPhysicalLambdaSearchPaidMaterial,good] using ht
      exact texHierarchyPhysicalLambdaLoopTrialFirstMaterial J V start sp vp origin c frame t prior
    · let roundPaid:=texHierarchyPhysicalLambdaTrialPaidMaterial J V start+1+texHierarchyPhysicalLambdaRecoveryPaidMaterial J V start+1
      obtain ⟨next,cut,nextFrame⟩:=texHierarchyPhysicalLambdaLoopRejectMaterial J V start sp vp origin c frame good
      have nextLast : TexHierarchyLambdaGoodMaterial J V (start+1+fuel):=by
        have eq : start+1+fuel=start+(fuel+1):=by omega
        rw [eq]
        exact last
      have nextPos : 0<start+1:=by omega
      by_cases before : t<roundPaid
      · exact texHierarchyPhysicalLambdaLoopRejectFirstMaterial J V start sp vp origin c frame good t before
      · let j:=t-roundPaid
        have split : t=roundPaid+j:=by dsimp [j];omega
        have paid : t<roundPaid+texHierarchyPhysicalLambdaSearchPaidMaterial J V fuel (start+1):=by
          simpa [texHierarchyPhysicalLambdaSearchPaidMaterial,good,roundPaid] using ht
        have within : j<texHierarchyPhysicalLambdaSearchPaidMaterial J V fuel (start+1):=by omega
        have same : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
            t (texHierarchyPhysicalLambdaSeedMaterial c)=texHierarchyPrimitiveRunMaterial
            (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial) j (texHierarchyPhysicalLambdaSeedMaterial next):=by
          rw [split,texHierarchyPrimitiveRunAppendMaterial,cut]
        rw [same]
        exact ih (start+1) nextPos nextLast next nextFrame j within

theorem texHierarchyPhysicalLambdaSelectorFirstMaterial (n : Nat)
    (origin : Fin 6→Int) (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n) 1 origin c) :
    ∀ t<texHierarchyPhysicalLambdaSearchPaidMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n)
        (texHierarchyClockJMaterial n-1) 1,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
        t (texHierarchyPhysicalLambdaSeedMaterial c)).state≠.inl (.inr 1) :=by
  let J:=texHierarchyClockJMaterial n
  let V:=texHierarchyClockVMaterial n
  have Jpos : 0<J:=by dsimp [J,texHierarchyClockJMaterial];omega
  have Vpos : 0<V:=by dsimp [V,texHierarchyClockVMaterial];omega
  have last : TexHierarchyLambdaGoodMaterial J V (1+(J-1)):=by
    have endIndex : 1+(J-1)=J:=by omega
    rw [endIndex]
    unfold TexHierarchyLambdaGoodMaterial
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (J*J) (show 1≤V by omega)
  exact texHierarchyPhysicalLambdaSearchFirstMaterial J V (J-1) 1 (by decide) Vpos last origin c frame

end TwoTapes.Physical.Preparation
