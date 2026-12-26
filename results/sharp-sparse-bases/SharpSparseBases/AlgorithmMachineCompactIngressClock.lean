module
public import SharpSparseBases.AlgorithmMachineCompactWidthSeed
public import SharpSparseBases.AlgorithmMachineCompactIngressPolynomial
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactIngressClock
open UnaryHornerCircuit CompactWidthHorner
open scoped BigOperators
def BoundedPoly (f:ℕ→ℕ):Prop:=∃ C k:ℕ,∀ S,f S≤C*(S+1)^k
theorem const_poly (C:ℕ):BoundedPoly (fun _=>C):=⟨C,0,by simp⟩
theorem id_poly:BoundedPoly id:=⟨1,1,by intro S;simp⟩
theorem add_poly {f g:ℕ→ℕ} (hf:BoundedPoly f) (hg:BoundedPoly g):BoundedPoly (fun S=>f S+g S):=by
  obtain ⟨C,k,hC⟩:=hf
  obtain ⟨D,l,hD⟩:=hg
  refine ⟨C+D,max k l,fun S=>?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hC S).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    ((hD S).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
theorem mul_poly {f g:ℕ→ℕ} (hf:BoundedPoly f) (hg:BoundedPoly g):BoundedPoly (fun S=>f S*g S):=by
  obtain ⟨C,k,hC⟩:=hf
  obtain ⟨D,l,hD⟩:=hg
  refine ⟨C*D,k+l,fun S=>?_⟩
  rw [pow_add]
  exact (Nat.mul_le_mul (hC S) (hD S)).trans (by ring_nf;rfl)
theorem mono_poly {f g:ℕ→ℕ} (h:∀S,f S≤g S) (hg:BoundedPoly g):BoundedPoly f:=by
  obtain ⟨C,k,hC⟩:=hg
  exact ⟨C,k,fun S=>(h S).trans (hC S)⟩
theorem horner_clock_poly (L:ℕ) {f:ℕ→ℕ} (hf:BoundedPoly f):BoundedPoly (fun S=>clock L (f S)):=by
  induction L generalizing f with
  | zero=>exact const_poly 1
  | succ L ih=>
    change BoundedPoly (fun S=>2*f S*f S+13*f S+23+clock L (f S*f S+f S))
    exact add_poly (add_poly (add_poly (mul_poly (mul_poly (const_poly 2) hf) hf) (mul_poly (const_poly 13) hf)) (const_poly 23))
      (ih (add_poly (mul_poly hf hf) hf))
noncomputable def coeffSum (p:Polynomial ℕ) (L:ℕ):ℕ:=∑ i:Fin L,p.coeff (L-1-i.val)
theorem seed_bound (p:Polynomial ℕ) (L S:ℕ) (i:Fin (2*L+2)):
    seed p L S i≤S+coeffSum p L:=by
  unfold seed
  split
  · omega
  · split
    next h=>
      let j:Fin L:=⟨i.val-(L+2),by omega⟩
      have he:2*L+1-i.val=L-1-j.val:=by dsimp [j];omega
      rw [he]
      have hh:p.coeff (L-1-j.val)≤coeffSum p L:=Finset.single_le_sum (f:=fun i:Fin L=>p.coeff (L-1-i.val)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
      omega
    · omega
theorem width_price_poly (p:Polynomial ℕ):
    BoundedPoly (fun S=>priceFrom gates 0 (seed p (p.natDegree+1) S)):=by
  let L:=p.natDegree+1
  exact mono_poly (fun S=>by
    have h:=price_bound (gates (L:=L)) 0 (seed p L S) (S+coeffSum p L) (seed_bound p L S)
    simpa only [Nat.sub_zero,id_eq,L] using h)
    (horner_clock_poly L (add_poly id_poly (const_poly (coeffSum p L))))
theorem padded_width_poly (p:Polynomial ℕ):BoundedPoly (fun S=>p.eval S):=by
  rw [show (fun S=>p.eval S)=fun S=>∑ i∈Finset.range (p.natDegree+1),p.coeff i*S^i by funext S;exact Polynomial.eval_eq_sum_range S]
  have pow_poly (i:ℕ):BoundedPoly (fun S=>S^i):=⟨1,i,by intro S;simpa using Nat.pow_le_pow_left (Nat.le_succ S) i⟩
  have aux (s:Finset ℕ):BoundedPoly (fun S=>∑ i∈s,p.coeff i*S^i):=by
    induction s using Finset.induction_on with
    | empty=>simpa using const_poly 0
    | insert i s h ih=>
      simp only [Finset.sum_insert h]
      exact add_poly (mul_poly (const_poly (p.coeff i)) (pow_poly i)) ih
  exact aux _
end SharpSparseBases.Algorithm.Binary.CompactIngressClock
