module
public import WindowTexOriginalHierarchyPhysicalLambdaLoopFrameMaterial
public import WindowTexOriginalHierarchyIntegerLambdaSelectorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact measured physical paid clock of the increasing
candidate search, determined by the actual trial lengths and
actual rejected recovery lengths. The last case is only used
when its genuine bound guarantees success. -/
def texHierarchyPhysicalLambdaSearchPaidMaterial (J V : Nat):Nat→Nat→Nat
  | 0,start=>texHierarchyPhysicalLambdaTrialPaidMaterial J V start
  | fuel+1,start=>
    if TexHierarchyLambdaGoodMaterial J V start then texHierarchyPhysicalLambdaTrialPaidMaterial J V start
    else texHierarchyPhysicalLambdaTrialPaidMaterial J V start+1+
      texHierarchyPhysicalLambdaRecoveryPaidMaterial J V start+1+
      texHierarchyPhysicalLambdaSearchPaidMaterial J V fuel (start+1)

/-- The fixed ordinary candidate selector reaches the actual
first successful integer candidate from the real ready frame.
Every failed iteration is the same physical trial and measured
recovery on the same static table, with a true next frame. The
success value is an actual unary template, not merely a number
in an abstract search. -/
theorem texHierarchyPhysicalLambdaSearchMaterial (J V fuel start : Nat)
    (sp : 0<start) (vp : 0<V)
    (last : TexHierarchyLambdaGoodMaterial J V (start+fuel))
    (origin : Fin 6→Int) (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial J V start origin c):
    let result:=texHierarchyLambdaSearchMaterial J V fuel start
    let paid:=texHierarchyPhysicalLambdaSearchPaidMaterial J V fuel start
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
      paid (texHierarchyPhysicalLambdaSeedMaterial c)
    out.state=.inl (.inr 1) ∧ out.heads 1=origin 1 ∧ TexHierarchyPhysicalUnaryOperandMaterial out 1 (origin 1) result :=by
  induction fuel generalizing start c with
  | zero=>
    intro result paid out
    have good : J*J≤start*start*V:=by simpa only [Nat.add_zero,TexHierarchyLambdaGoodMaterial] using last
    exact texHierarchyPhysicalLambdaLoopSuccessMaterial J V start sp vp origin c frame good
  | succ fuel ih=>
    intro result paid out
    by_cases good : TexHierarchyLambdaGoodMaterial J V start
    · have resultEq : result=start:=by simp [result,texHierarchyLambdaSearchMaterial,good]
      have paidEq : paid=texHierarchyPhysicalLambdaTrialPaidMaterial J V start:=by
        simp [paid,texHierarchyPhysicalLambdaSearchPaidMaterial,good]
      have actual : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
          (texHierarchyPhysicalLambdaTrialPaidMaterial J V start) (texHierarchyPhysicalLambdaSeedMaterial c):=by unfold out;rw [paidEq]
      rw [resultEq,actual]
      exact texHierarchyPhysicalLambdaLoopSuccessMaterial J V start sp vp origin c frame good
    · let roundPaid:=texHierarchyPhysicalLambdaTrialPaidMaterial J V start+1+texHierarchyPhysicalLambdaRecoveryPaidMaterial J V start+1
      obtain ⟨next,cut,nextFrame⟩:=texHierarchyPhysicalLambdaLoopRejectMaterial J V start sp vp origin c frame good
      have nextLast : TexHierarchyLambdaGoodMaterial J V (start+1+fuel):=by
        have eq : start+1+fuel=start+(fuel+1):=by omega
        rw [eq]
        exact last
      have nextPos : 0<start+1:=by omega
      have later:=ih (start+1) nextPos nextLast next nextFrame
      have value : result=texHierarchyLambdaSearchMaterial J V fuel (start+1):=by
        simp [result,texHierarchyLambdaSearchMaterial,good]
      have clock : paid=roundPaid+texHierarchyPhysicalLambdaSearchPaidMaterial J V fuel (start+1):=by
        simp [paid,texHierarchyPhysicalLambdaSearchPaidMaterial,good,roundPaid]
      have actual : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
          (texHierarchyPhysicalLambdaSearchPaidMaterial J V fuel (start+1)) (texHierarchyPhysicalLambdaSeedMaterial next):=by
        unfold out
        rw [clock,texHierarchyPrimitiveRunAppendMaterial,cut]
      rw [value,actual]
      exact later

/-- The literal integer lambda of the manuscript, physically
produced as a unary template by the measured fixed increasing
search from candidate one. Inputs are the actual ready
physical J² and V tapes and two real unary singletons. -/
theorem texHierarchyPhysicalLambdaSelectorMaterial (n : Nat)
    (origin : Fin 6→Int) (c : TexHierarchyOrdinaryConfigurationMaterial 6 (Fin 5) (Option Bool))
    (frame : TexHierarchyPhysicalLambdaFrameMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n) 1 origin c):
    let J:=texHierarchyClockJMaterial n
    let V:=texHierarchyClockVMaterial n
    let paid:=texHierarchyPhysicalLambdaSearchPaidMaterial J V (J-1) 1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial)
      paid (texHierarchyPhysicalLambdaSeedMaterial c)
    out.state=.inl (.inr 1) ∧ out.heads 1=origin 1 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 1 (origin 1) (texHierarchyClockLambdaMaterial n) :=by
  intro J V paid out
  have Jpos : 0<J:=by dsimp [J,texHierarchyClockJMaterial];omega
  have Vpos : 0<V:=by dsimp [V,texHierarchyClockVMaterial];omega
  have last : TexHierarchyLambdaGoodMaterial J V (1+(J-1)):=by
    have endIndex : 1+(J-1)=J:=by omega
    rw [endIndex]
    unfold TexHierarchyLambdaGoodMaterial
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (J*J) (show 1≤V by omega)
  exact texHierarchyPhysicalLambdaSearchMaterial J V (J-1) 1 (by decide) Vpos last origin c frame

end TwoTapes.Physical.Preparation
