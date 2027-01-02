module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

/-- Exact greedy threshold exchange, including fractional final segments
and arbitrary ties. An allocation using no more cost than the threshold
allocation cannot have greater height. -/
theorem fractional_threshold_optimal {ι:Type*} (U:Finset ι)
    (cost gain x y:ι→ℝ) (price:ℝ) (hprice:0≤price)
    (hx0:∀ i∈U,0≤x i) (hx1:∀ i∈U,x i≤1)
    (hhigh:∀ i∈U,price*cost i<gain i→y i=1)
    (hlow:∀ i∈U,gain i<price*cost i→y i=0)
    (hcost:(∑ i∈U,cost i*x i)≤∑ i∈U,cost i*y i) :
    (∑ i∈U,gain i*x i)≤∑ i∈U,gain i*y i := by
  have hp :
      (∑ i∈U,(gain i-price*cost i)*x i)≤
        ∑ i∈U,(gain i-price*cost i)*y i := by
    apply sum_le_sum
    intro i hi
    rcases lt_trichotomy (price*cost i) (gain i) with hh|he|hl
    · rw [hhigh i hi hh]
      exact mul_le_mul_of_nonneg_left (hx1 i hi) (sub_nonneg.mpr hh.le)
    · simp [he]
    · rw [hlow i hi hl]
      exact mul_le_mul_of_nonpos_left (hx0 i hi) (sub_nonpos.mpr hl.le)
  have ident (z:ι→ℝ) :
      (∑ i∈U,gain i*z i)=
        (∑ i∈U,(gain i-price*cost i)*z i)+price*(∑ i∈U,cost i*z i) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [ident x,ident y]
  exact add_le_add hp (mul_le_mul_of_nonneg_left hcost hprice)

/-- The scalar gain in the paper, with literal positive digit index j. -/
noncomputable def segmentGain (j:ℕ) : ℝ := Real.log (1+1/(j:ℝ))

theorem segmentGain_bounds {j:ℕ} (hj:0<j) :
    1/((j:ℝ)+1)≤segmentGain j ∧ segmentGain j≤1/(j:ℝ) := by
  have hj0:0<(j:ℝ):=by exact_mod_cast hj
  have hz:0<1+1/(j:ℝ):=by positivity
  have htop:=Real.log_le_sub_one_of_pos hz
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hi
  have he : 1-(1+1/(j:ℝ))⁻¹=1/((j:ℝ)+1) := by field_simp;ring
  constructor
  · rw [←he]
    unfold segmentGain
    linarith
  · unfold segmentGain
    linarith

theorem segmentGain_pos {j:ℕ} (hj:0<j) : 0<segmentGain j :=
  (by positivity : 0<(1:ℝ)/((j:ℝ)+1)).trans_le (segmentGain_bounds hj).1

theorem segmentGain_strictAnti {j k:ℕ} (hj:0<j) (hjk:j<k) :
    segmentGain k<segmentGain j := by
  have hj0:0<(j:ℝ):=by exact_mod_cast hj
  have hk0:0<(k:ℝ):=by exact_mod_cast hj.trans hjk
  have hlt:(j:ℝ)<(k:ℝ):=by exact_mod_cast hjk
  unfold segmentGain
  apply Real.log_lt_log (by positivity)
  linarith [one_div_lt_one_div_of_lt hj0 hlt]

end Erdos1189
