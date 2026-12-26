module
public import SharpSparseBases.AlgorithmMachineLocalAddressChain
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalAddressChain

theorem price_bound {K:ℕ} (i:Fin K) (p U:ℕ) (rad digit:Fin K→ℕ)
    (hr:∀j,rad j≤U) (hd:∀j,digit j≤U):
    priceFrom i p rad digit ≤ (K-i.val)*((p+1)*(U+1)^(K-i.val)*(2*U+3)+2*U+5) := by
  rw [priceFrom]
  let C:=(p+1)*(U+1)^(K-i.val)
  have hp:p≤C:=by
    have hpow:0<(U+1)^(K-i.val):=Nat.pow_pos (by omega)
    have hh:=Nat.mul_le_mul_left (p+1) (show 1≤(U+1)^(K-i.val) by omega)
    dsimp [C]
    simpa using (Nat.le_succ p).trans (by simpa using hh)
  have hlocal:p*(2*rad i+3)+2*digit i+5≤C*(2*U+3)+2*U+5:=by
    have hm:=Nat.mul_le_mul hp (show 2*rad i+3≤2*U+3 by have:=hr i;omega)
    have:=hd i
    omega
  change _ ≤ (K-i.val)*(C*(2*U+3)+2*U+5)
  by_cases hi:i.val+1<K
  · rw [dite_eq_left hi]
    let j:Fin K:=⟨i.val+1,hi⟩
    have hnext:=price_bound j (p*rad i+digit i) U rad digit hr hd
    have hC:(p*rad i+digit i+1)*(U+1)^(K-j.val)≤C:=by
      have hm:=Nat.mul_le_mul_left p (hr i)
      have hnew:p*rad i+digit i+1≤(p+1)*(U+1):=by
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
        have:=hd i
        omega
      have hh:=Nat.mul_le_mul_right ((U+1)^(K-j.val)) hnew
      rw [Nat.mul_assoc,←pow_succ'] at hh
      have he:K-j.val+1=K-i.val:=by dsimp [j];omega
      rwa [he] at hh
    have hcoef:(p*rad i+digit i+1)*(U+1)^(K-j.val)*(2*U+3)+2*U+5≤C*(2*U+3)+2*U+5:=by
      have hh:=Nat.mul_le_mul_right (2*U+3) hC
      omega
    have htail:=hnext.trans (Nat.mul_le_mul_left (K-j.val) hcoef)
    have he:K-i.val=K-j.val+1:=by dsimp [j];omega
    rw [he,Nat.add_mul,Nat.one_mul]
    dsimp [j] at htail ⊢
    omega
  · rw [dite_eq_right hi,Nat.add_zero]
    have he:K-i.val=1:=by omega
    rw [he,Nat.one_mul]
    exact hlocal
termination_by K-i.val
decreasing_by omega

end SharpSparseBases.Algorithm.Binary.LocalAddressChain
