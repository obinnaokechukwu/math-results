module
public import SharpSparseBases.AlgorithmMachineParameterFloorProduct
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ParameterFloorProduct
open scoped BigOperators
def sizeCap (d P:ℕ):ℕ:=32*(P+1)^(d+4)
def stagePrice (d P:ℕ):ℕ:=
  let Q:=sizeCap d P
  Q*CapacityUnary.stageClock (d+1) Q+Q*CapacityUnary.stageClock 5 Q+(Q+1)*(3*Q+5)+6

theorem source_parameter_bounds {d:ℕ} (r A v P:ℕ) (b:Fin d→ℕ)
    (hr:r≤P) (hA:A≤P^(d+1)) (hv:v≤r) (hm:2^v≤r) (hb:∀i,b i≤r):
    let Q:=sizeCap d P
    (∀i,sourceNumerator r b i≤Q) ∧ (∀i,sourceDenominator A v i≤Q) ∧
      r*(∏i,b i)≤Q ∧ 2^v*(32*A*(v+1)^2)≤Q :=by
  intro Q
  have hP:0<P+1:=by omega
  have h1:P+1≤(P+1)^(d+4):=by
    calc P+1=(P+1)^1:=by simp
         _≤(P+1)^(d+4):=Nat.pow_le_pow_right hP (show 1≤d+4 by omega)
  have hX:(P+1)^(d+4)≤Q:=by unfold Q sizeCap;omega
  have hP':P≤Q:=by omega
  have hv':v+1≤Q:=by omega
  have hA':A≤Q:=hA.trans ((Nat.pow_le_pow_left (by omega : P≤P+1) _).trans
    ((Nat.pow_le_pow_right hP (show d+1≤d+4 by omega)).trans hX))
  have h32:32≤Q:=by
    unfold Q sizeCap
    have h:0<(P+1)^(d+4):=by positivity
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact hr.trans hP'
    · exact (hb j).trans (hr.trans hP')
  · intro i
    fin_cases i
    · exact hm.trans (hr.trans hP')
    · exact h32
    · exact hA'
    · exact hv'
    · exact hv'
  · have hprod:∏i,b i≤P^d:=by
      calc _≤∏ _i:Fin d,P:=Finset.prod_le_prod fun i _=>(hb i).trans hr
           _=_:=by simp
    calc _≤P*P^d:=Nat.mul_le_mul hr hprod
         _=P^(d+1):=by rw [pow_succ,Nat.mul_comm]
         _≤(P+1)^(d+4):=(Nat.pow_le_pow_left (by omega : P≤P+1) _).trans
            (Nat.pow_le_pow_right hP (by omega))
         _≤Q:=hX
  · calc _≤(P+1)*(32*(P+1)^(d+1)*(P+1)^2):=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul_left 32
        (hA.trans (Nat.pow_le_pow_left (by omega : P≤P+1) _)))
          (Nat.pow_le_pow_left (by omega) _))
       _=Q:=by unfold Q sizeCap;rw [show d+4=1+(d+1)+2 by omega,pow_add,pow_add,pow_one];ring

theorem source_price_bound {d:ℕ} (r A v P:ℕ) (b:Fin d→ℕ)
    (hr:r≤P) (hA:A≤P^(d+1)) (hv:v≤r) (hm:2^v≤r) (hb:∀i,b i≤r):
    let Q:=sizeCap d P
    let T:=r*∏i,b i
    let den:=2^v*(32*A*(v+1)^2)
    T*CapacityUnary.stageClock (d+1) Q+den*CapacityUnary.stageClock 5 Q+(T+1)*(3*den+5)+6≤stagePrice d P:=by
  intro Q T den
  have H:=source_parameter_bounds r A v P b hr hA hv hm hb
  have ht:T≤Q:=H.2.2.1
  have hd:den≤Q:=H.2.2.2
  unfold stagePrice
  change _≤Q*CapacityUnary.stageClock (d+1) Q+Q*CapacityUnary.stageClock 5 Q+(Q+1)*(3*Q+5)+6
  have h1:=Nat.mul_le_mul_right (CapacityUnary.stageClock (d+1) Q) ht
  have h2:=Nat.mul_le_mul_right (CapacityUnary.stageClock 5 Q) hd
  have h3:=Nat.mul_le_mul (show T+1≤Q+1 by omega) (show 3*den+5≤3*Q+5 by omega)
  omega
end SharpSparseBases.Algorithm.Binary.ParameterFloorProduct
