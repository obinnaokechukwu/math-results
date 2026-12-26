module
public import SharpSparseBases.AlgorithmMachineMultiplierProductLoop
public import SharpSparseBases.AlgorithmMachinePivotInteger
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MultiplierProduct
open Turing ConditionalTM2
/-- Exact literal product loop, with uniform factor cap rather than
positivity of every factor. This covers the source s=1 pivot branch,
whose miss numerator may be zero. -/
theorem encoded_bounded (w x S:ℕ) (ys:List ℕ) (hS:1≤S) (hx:x<2^w) (hcap:S<2^w)
    (hy:∀y∈ys,y≤S) (hprod:x*S^ys.length<2^w):
    ∃n≤ys.length*(20*w^2+21*w+9)+w+3,
      Ticks (TM2.step machine) n (input w x ys) (output w (x*ys.prod)):=by
  induction ys generalizing x with
  | nil=>exact ⟨w+3,by simp,by simpa using finish w x⟩
  | cons y ys ih=>
    have hy':y≤S:=hy y (by simp)
    have H:x*y*S^ys.length≤x*S^(y::ys).length:=by
      simp only [List.length_cons,pow_succ]
      calc _≤x*S*S^ys.length:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy')
           _=_:=by ring
    have htail:=H.trans_lt hprod
    have hxy:x*y<2^w:=by
      have hpos:0<S^ys.length:=pow_pos (by omega) _
      exact (Nat.le_mul_of_pos_right _ hpos).trans_lt htail
    obtain ⟨n,hn,ht⟩:=one_factor w x y ys hx (hy'.trans_lt hcap) hxy
    obtain ⟨m,hm,hr⟩:=ih (x*y) hxy (fun j hj=>hy j (by simp [hj])) htail
    refine ⟨n+m,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,one_mul];omega
    · simp only [List.prod_cons,←Nat.mul_assoc]
      exact ticks_join ht hr

end SharpSparseBases.Algorithm.Binary.MultiplierProduct

namespace SharpSparseBases.Algorithm.Binary.PivotInteger
open Turing ConditionalTM2
def missFactors {C:ℕ} (s:ℕ) (ms:List (Finset (Fin C))) (a:Fin C):List ℕ:=
  ms.map fun M=>if a∈M then s-1 else s

theorem encoded_miss {C:ℕ} (w s:ℕ) (ms:List (Finset (Fin C))) (a:Fin C)
    (hs:0<s) (h1:1<2^w) (hcap:s<2^w) (hpow:s^ms.length<2^w):
    ∃n≤ms.length*(20*w^2+21*w+9)+w+3,
      Ticks (TM2.step MultiplierProduct.machine) n
      (MultiplierProduct.input w 1 (missFactors s ms a)) (MultiplierProduct.output w (missNum s ms a)):=by
  have hf:∀x∈missFactors s ms a,x≤s:=by
    intro x hx
    obtain ⟨M,_,rfl⟩:=List.mem_map.mp hx
    split <;> omega
  have hp:1*s^(missFactors s ms a).length<2^w:=by simpa [missFactors] using hpow
  obtain ⟨n,hn,hr⟩:=MultiplierProduct.encoded_bounded w 1 s (missFactors s ms a) hs h1 hcap hf hp
  rw [Nat.one_mul,show (missFactors s ms a).prod=missNum s ms a from (missNum_as_product s ms a).symm] at hr
  exact ⟨n,by simpa [missFactors] using hn,hr⟩
end SharpSparseBases.Algorithm.Binary.PivotInteger
