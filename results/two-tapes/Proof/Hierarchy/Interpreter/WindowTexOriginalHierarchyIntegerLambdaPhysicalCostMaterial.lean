module
public import WindowTexOriginalHierarchyPhysicalLambdaSelectorMaterial
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPositiveNatPowTwoDominatesMaterial (j : Nat):j+1≤2^j :=by
  induction j with
  | zero=>decide
  | succ j ih=>
    rw [Nat.pow_succ]
    omega

theorem texHierarchyClockVLeJMaterial (n : Nat):
    1≤texHierarchyClockVMaterial n ∧ texHierarchyClockVMaterial n≤texHierarchyClockJMaterial n :=by
  let J:=texHierarchyClockJMaterial n
  have positive : J≠0:=by dsimp [J,texHierarchyClockJMaterial];omega
  have bound:=texHierarchyPositiveNatPowTwoDominatesMaterial J
  have lt : J<2^J:=by omega
  have logLt : J.log2<J:=(Nat.log2_lt positive).2 lt
  change 1≤1+J.log2∧1+J.log2≤J
  omega

/-- One measured physical candidate trial and its measured
recovery have a polynomial J³ charge whenever lambda,V≤J.
This is the actual clock derived from product, compare, append
and home banks, including all explicit phase seams. -/
theorem texHierarchyPhysicalLambdaRoundCostMaterial (J V lambda : Nat)
    (jp : 1≤J) (vl : V≤J) (ll : lambda≤J):
    texHierarchyPhysicalLambdaTrialPaidMaterial J V lambda≤24*(J*J*J) ∧
    texHierarchyPhysicalLambdaRecoveryPaidMaterial J V lambda≤30*(J*J) :=by
  have l2 : lambda*lambda≤J*J:=Nat.mul_le_mul ll ll
  have l3 : lambda*lambda*V≤J*J*J:=Nat.mul_le_mul l2 vl
  have oneJ : 1≤J:=jp
  have j2 : J≤J*J:=by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left J jp)
  have j3 : J*J≤J*J*J:=by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (J*J) jp)
  have minBound : min (J*J) (lambda*lambda*V)≤J*J:=Nat.min_le_left _ _
  have trialEq : texHierarchyPhysicalLambdaTrialPaidMaterial J V lambda=
      3*(lambda*lambda*V)+6*(lambda*lambda)+3*lambda+11+min (J*J) (lambda*lambda*V):=by
    unfold texHierarchyPhysicalLambdaTrialPaidMaterial
    ring
  have recoveryEq : texHierarchyPhysicalLambdaRecoveryPaidMaterial J V lambda=
      lambda*lambda+2*min (J*J) (lambda*lambda*V)+3*lambda+24:=by
    unfold texHierarchyPhysicalLambdaRecoveryPaidMaterial
    ring
  constructor
  · rw [trialEq];omega
  · rw [recoveryEq];omega

/-- The actual measured selector's at most J successive
candidate tests cost at most 56 J^4. This estimate counts
actual recovery rounds even when the logical inequality is
false and does not replace them by a unit-cost arithmetic
instruction. -/
theorem texHierarchyPhysicalLambdaSearchCostMaterial (J V fuel start : Nat)
    (jp : 1≤J) (vl : V≤J) (room : start+fuel≤J):
    texHierarchyPhysicalLambdaSearchPaidMaterial J V fuel start≤(fuel+1)*(56*(J*J*J)) :=by
  induction fuel generalizing start with
  | zero=>
    have ll : start≤J:=by omega
    have cost:=(texHierarchyPhysicalLambdaRoundCostMaterial J V start jp vl ll).1
    simp only [texHierarchyPhysicalLambdaSearchPaidMaterial,Nat.zero_add,Nat.one_mul]
    omega
  | succ fuel ih=>
    have ll : start≤J:=by omega
    obtain ⟨trial,recovery⟩:=texHierarchyPhysicalLambdaRoundCostMaterial J V start jp vl ll
    have J2le : J*J≤J*J*J:=by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (J*J) jp)
    have Jle : J≤J*J:=by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left J jp)
    have oneCost : 2≤2*(J*J*J):=by omega
    by_cases good : TexHierarchyLambdaGoodMaterial J V start
    · rw [texHierarchyPhysicalLambdaSearchPaidMaterial,ite_eq_left good]
      have mulBound : 56*(J*J*J)≤(fuel+1+1)*(56*(J*J*J)):=by
        simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (56*(J*J*J)) (show 1≤fuel+1+1 by omega))
      omega
    · rw [texHierarchyPhysicalLambdaSearchPaidMaterial,ite_eq_right good]
      have tailBound:=ih (start+1) (by omega)
      have expand : (fuel+1+1)*(56*(J*J*J))=(fuel+1)*(56*(J*J*J))+56*(J*J*J):=by ring
      rw [expand]
      omega

theorem texHierarchyClockLambdaSearchCostMaterial (n : Nat):
    texHierarchyPhysicalLambdaSearchPaidMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n)
      (texHierarchyClockJMaterial n-1) 1≤56*(texHierarchyClockJMaterial n)^4 :=by
  let J:=texHierarchyClockJMaterial n
  let V:=texHierarchyClockVMaterial n
  have jp : 1≤J:=by dsimp [J,texHierarchyClockJMaterial];omega
  have vl : V≤J:=(texHierarchyClockVLeJMaterial n).2
  have room : 1+(J-1)≤J:=by omega
  have bound:=texHierarchyPhysicalLambdaSearchCostMaterial J V (J-1) 1 jp vl room
  have count : (J-1)+1=J:=by omega
  rw [count] at bound
  have exactEq : J*(56*(J*J*J))=56*J^4:=by ring
  rw [exactEq] at bound
  exact bound

end TwoTapes.Physical.Preparation
