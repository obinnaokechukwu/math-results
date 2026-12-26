module
public import SharpSparseBases.AlgorithmPivot
public import SharpSparseBases.AlgorithmMachineBinaryWord
import Mathlib.Tactic

/-! Exact nonnegative integer wires for pivot probabilities and ratio comparisons.
The common denominator is a power of s (the actual number of selected rows).
No rational approximation or floating-point arithmetic. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

def missNumerator {C:ℕ} (s:ℕ) (cs:List (PivotColumn C)) (a:Fin C) : ℕ :=
  (cs.map fun x=>if a∈x.2 then s-1 else s).prod

theorem missNumerator_bound {C:ℕ} (s:ℕ) (cs:List (PivotColumn C)) (a:Fin C) :
    missNumerator s cs a≤s^cs.length := by
  induction cs with
  | nil=>simp [missNumerator]
  | cons x xs ih=>
    simp only [missNumerator,List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (by split <;> omega) ih

theorem missNumerator_exact {C:ℕ} (s:ℕ) (hs:0<s) (cs:List (PivotColumn C)) (a:Fin C) :
    missProb (1/(s:ℚ)) cs a=(missNumerator s cs a:ℚ)/(s:ℚ)^cs.length := by
  have hs':(s:ℚ)≠0:=by exact_mod_cast hs.ne'
  induction cs with
  | nil=>simp [missNumerator,missProb]
  | cons x xs ih=>
    change (if a∈x.2 then 1-1/(s:ℚ) else 1)*missProb (1/(s:ℚ)) xs a=_
    rw [ih]
    unfold missNumerator
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ',Nat.cast_mul]
    by_cases h:a∈x.2
    · simp [h,Nat.cast_sub (show 1≤s by omega)]
      field_simp [hs']
    · simp [h]
      field_simp [hs']

def coverageNumerator {C:ℕ} (s:ℕ) (U:Finset (Fin C)) (cs:List (PivotColumn C)) : ℕ :=
  ∑ a:Fin C,if a∈U then s^cs.length else s^cs.length-missNumerator s cs a

theorem coverageNumerator_bound {C:ℕ} (s:ℕ) (U:Finset (Fin C)) (cs:List (PivotColumn C)) :
    coverageNumerator s U cs≤C*s^cs.length := by
  unfold coverageNumerator
  calc
    _ ≤ ∑ _a:Fin C,s^cs.length:=Finset.sum_le_sum (fun _ _=>by split <;> omega)
    _ = _:=by simp

theorem coverageNumerator_exact {C:ℕ} (s:ℕ) (hs:0<s) (U:Finset (Fin C)) (cs:List (PivotColumn C)) :
    pivotCoverage (1/(s:ℚ)) U cs=(coverageNumerator s U cs:ℚ)/(s:ℚ)^cs.length := by
  unfold pivotCoverage coverageNumerator
  rw [Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h:a∈U
  · simp [h,show (s:ℚ)≠0 by exact_mod_cast hs.ne']
  · simp only [h,ite_false,Nat.cast_sub (missNumerator_bound s cs a),Nat.cast_pow]
    rw [missNumerator_exact s hs,sub_div,div_self (pow_ne_zero _ (by exact_mod_cast hs.ne'))]

/-- With a common positive input cost denominator D, the literal pivot
expected cost and coverage ratio has nonnegative integer numerator and denominator. -/
def pivotRatioWires {C:ℕ} (s D base sum:ℕ) (U:Finset (Fin C)) (cs:List (PivotColumn C)) : ℕ×ℕ :=
  ((s*base+sum)*s^cs.length,D*s*coverageNumerator s U cs)

theorem pivotRatioWires_exact {C:ℕ} (s D base sum:ℕ) (hs:0<s) (hD:0<D)
    (U:Finset (Fin C)) (cs:List (PivotColumn C))
    (c:ℚ) (hc:c=(base:ℚ)/D) (hsum:(cs.map Prod.fst).sum=(sum:ℚ)/D)
    (hU:0<pivotCoverage (1/(s:ℚ)) U cs) :
    pivotCost (1/(s:ℚ)) c cs/pivotCoverage (1/(s:ℚ)) U cs=
      ((pivotRatioWires s D base sum U cs).1:ℚ)/(pivotRatioWires s D base sum U cs).2 ∧
      0<(pivotRatioWires s D base sum U cs).2 := by
  have hs':(s:ℚ)≠0:=by exact_mod_cast hs.ne'
  have hD':(D:ℚ)≠0:=by exact_mod_cast hD.ne'
  have hcov:0<coverageNumerator s U cs := by
    rw [coverageNumerator_exact s hs] at hU
    exact_mod_cast (show 0<(coverageNumerator s U cs:ℚ) from (div_pos_iff.mp hU).resolve_right (by simp) |>.1)
  refine ⟨?_,by unfold pivotRatioWires;positivity⟩
  rw [coverageNumerator_exact s hs]
  unfold pivotCost pivotRatioWires
  rw [hc,hsum]
  push_cast
  field_simp [hs',hD',show (coverageNumerator s U cs:ℚ)≠0 by exact_mod_cast hcov.ne']

theorem coverageNumerator_width {C:ℕ} (s w:ℕ) (hs:s<2^w) (hC:C<2^w)
    (U:Finset (Fin C)) (cs:List (PivotColumn C)) :
    coverageNumerator s U cs<2^(w*(cs.length+1)) := by
  have hp:s^cs.length≤(2^w)^cs.length:=Nat.pow_le_pow_left hs.le _
  apply lt_of_le_of_lt (coverageNumerator_bound s U cs)
  calc
    C*s^cs.length ≤ C*(2^w)^cs.length:=Nat.mul_le_mul_left _ hp
    _ < 2^w*(2^w)^cs.length:=Nat.mul_lt_mul_of_pos_right hC (by positivity)
    _ = 2^(w*(cs.length+1)) := by rw [Nat.mul_succ,pow_add,pow_mul,mul_comm]

end SharpSparseBases.Algorithm
