module
public import SharpSparseBases.AlgorithmTwoFactor
import Mathlib.Tactic

/-! Literal descending-factorial denominator clearing by the product of
the successive positive integers from i+1 to l. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

def factorialTail (i n : ℕ) : List ℕ := (List.range n).map fun j=>i+1+j

theorem factorialTail_length (i n : ℕ) : (factorialTail i n).length=n := by simp [factorialTail]

theorem factorialTail_cons (i n : ℕ) :
    factorialTail i (n+1)=(i+1)::factorialTail (i+1) n := by
  unfold factorialTail
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Nat.add_zero,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro j _
  omega

theorem factorialTail_prod (i n : ℕ) : (factorialTail i n).prod*i.factorial=(i+n).factorial := by
  induction n with
  | zero=>simp [factorialTail]
  | succ n ih=>
    unfold factorialTail at *
    rw [List.range_succ,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
    rw [←Nat.add_assoc i n 1,show (i+n+1).factorial=(i+n+1)*(i+n).factorial from Nat.factorial_succ _]
    rw [←ih]
    ring

theorem factorialTail_weight (i n : ℕ) : (factorialTail i n).prod=factorialWeight (i+n) i := by
  have h₁:=factorialTail_prod i n
  have h₂:=factorialWeight_exact (l:=i+n) (i:=i) (by omega)
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos i) (h₁.trans h₂.symm)

theorem factorialTail_mem_bounds (i n : ℕ) (x : ℕ) (hx : x∈factorialTail i n) : 0 < x ∧ x ≤ i+n := by
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
  have h := List.mem_range.mp hj
  omega

end SharpSparseBases.Algorithm
