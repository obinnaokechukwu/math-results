module
public import SharpSparseBases.AlgorithmMachineAxisCompactWidth
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisCompactWidth
open SharpSparseBases.Algorithm AxisClearedWeights
open scoped BigOperators

theorem pivot_base_bound {d:ℕ} (fr:Fin (d+2)→Fraction) (S P s n:ℕ)
    (hs:s≤P) (hn:n≤P)
    (hf:∀i,cleared fr i<2^AxisSelectedWeight.sourceWidth d S):
    s*cleared fr 0+(∑i:Fin d,cleared fr i.castSucc.succ)+n*cleared fr (Fin.last (d+1))
      ≤(2*P+d)*2^AxisSelectedWeight.sourceWidth d S:=by
  let q:=2^AxisSelectedWeight.sourceWidth d S
  have h1:s*cleared fr 0≤P*q:=Nat.mul_le_mul hs (hf _).le
  have h2:n*cleared fr (Fin.last (d+1))≤P*q:=Nat.mul_le_mul hn (hf _).le
  have h3:(∑i:Fin d,cleared fr i.castSucc.succ)≤d*q:=by
    calc _≤∑ _i:Fin d,q:=Finset.sum_le_sum fun i _=>(hf i.castSucc.succ).le
         _=_:=by simp
  calc _≤P*q+d*q+P*q:=by omega
       _=_:=by ring

theorem pivot_cross_full_bound {C:ℕ} (d S P s B W:ℕ) (U:Finset (Fin C)) (ms:List (Finset (Fin C)))
    (hC:C≤P) (hs:s≤P) (hm:ms.length≤P)
    (hB:B≤(2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S):
    s*(PivotInteger.costNum s B W ms.length*PivotInteger.coverageNum s U ms)<2^pivotWidth d S P:=by
  let w:=AxisSelectedWeight.sourceWidth d S
  have hp:P≤2^P:=nat_le_pow P
  have hD:2*P+d+1≤2^(2*P+d+1):=nat_le_pow _
  have hb:B≤2^(w+2*P+d+1):=by
    calc B≤(2*P+d+1)*2^w:=hB
      _≤2^(2*P+d+1)*2^w:=Nat.mul_le_mul_right _ hD
      _=_:=by rw [←pow_add];congr 1;omega
  have hc:PivotInteger.costNum s B W ms.length≤2^(w+3*P+d+2):=by
    unfold PivotInteger.costNum
    have h1:s*B≤2^P*2^(w+2*P+d+1):=Nat.mul_le_mul (hs.trans hp) hb
    have h2:ms.length*W≤2^P*2^w:=Nat.mul_le_mul (hm.trans hp) hW
    rw [←pow_add] at h1 h2
    have he:P+(w+2*P+d+1)=w+3*P+d+1:=by omega
    rw [he] at h1
    have hh:=h2.trans (Nat.pow_le_pow_right (by decide : 0<2) (show P+w≤w+3*P+d+1 by omega))
    rw [show w+3*P+d+2=(w+3*P+d+1)+1 by omega,pow_succ]
    omega
  calc _≤2^P*(2^(w+3*P+d+2)*2^(P*P+P)):=Nat.mul_le_mul (hs.trans hp)
          (Nat.mul_le_mul hc (pivot_num_bound P s U ms hC hs hm))
       _=2^(w+P*P+5*P+d+2):=by rw [←pow_add,←pow_add];congr 1;omega
       _<2^pivotWidth d S P:=Nat.pow_lt_pow_right (by decide) (by unfold pivotWidth;dsimp [w];omega)

end SharpSparseBases.Algorithm.Binary.AxisCompactWidth
