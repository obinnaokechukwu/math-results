module
public import Erdos1189.PrimeReciprocalAbel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open MeasureTheory intervalIntegral
open scoped BigOperators

/-- The genuine constant extracted from the convergent error integral. -/
noncomputable def mertensReciprocalConstant : ℝ :=
  1-Real.log (Real.log 2)+∫ t in Set.Ioi 2,mertensErrorKernel t

private theorem invDivLog_integrable {x:ℝ} (hx:2≤x) :
    IntervalIntegrable (fun t:ℝ=>t⁻¹/Real.log t) volume 2 x := by
  apply ContinuousOn.intervalIntegrable_of_Icc hx
  intro t ht
  have ht0:t≠0:=by linarith [ht.1]
  have ht1:1<t:=by linarith [ht.1]
  exact ((continuousAt_id.inv₀ ht0).div (Real.continuousAt_log ht0) (Real.log_pos ht1).ne').continuousWithinAt

/-- Exact separation of the main term and the error integral in Abel's
formula. The necessary finite integral is the restriction of the genuine
globally integrable error. -/
theorem primeReciprocal_main_error {x:ℝ} (hx:2≤x)
    (hInt:IntegrableOn mertensErrorKernel (Set.Ioi 2) volume) :
    primeReciprocalHarmonic x =
      primeLogHarmonic x/Real.log x +
      (Real.log (Real.log x)-Real.log (Real.log 2)) +
        ∫ t in 2..x,mertensErrorKernel t := by
  have hI : IntervalIntegrable mertensErrorKernel volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      (hInt.mono_set Set.Ioc_subset_Ioi_self)
  have he :
      (∫ t in 2..x,mertensKernel t*primeLogHarmonic t) =
        ∫ t in 2..x,t⁻¹/Real.log t+mertensErrorKernel t := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1:1<t:=by linarith [ht.1]
    have hlog:(Real.log t)≠0:=(Real.log_pos ht1).ne'
    have ht0:t≠0:=by linarith
    unfold mertensErrorKernel mertensKernel
    field_simp [ht0,hlog]
    ring
  rw [primeReciprocal_abel hx,he,intervalIntegral.integral_add (invDivLog_integrable hx) hI,
    integral_inv_div_log (by norm_num) (by linarith)]
  ring

/-- Second quantitative Mertens estimate, exactly the paper's
Σ_{p≤x}1/p = log log x + C₀ + O(1/log x), with a proved constant
and an explicit eventual error bound. -/
theorem primeReciprocalHarmonic_error :
    ∃ C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x→
      |primeReciprocalHarmonic x - Real.log (Real.log x)-mertensReciprocalConstant|
         ≤ C/Real.log x := by
  obtain ⟨K,hK,hError⟩:=primeLogHarmonic_error
  have hInt:=mertensErrorKernel_integrable K hError
  refine ⟨2*K,by linarith,?_⟩
  intro x hx
  have hx1:1<x:=by linarith
  have hlog:0<Real.log x:=Real.log_pos hx1
  have hIntx:IntegrableOn mertensErrorKernel (Set.Ioi x) volume :=
    hInt.mono_set (fun _ ht=>hx.trans_lt ht)
  have hSplit:=intervalIntegral.integral_interval_add_Ioi hInt hIntx
  have hmain:=primeReciprocal_main_error hx hInt
  have hA:primeLogHarmonic x/Real.log x =
      1+(primeLogHarmonic x-Real.log x)/Real.log x := by
    field_simp
    ring
  have hE:primeReciprocalHarmonic x-Real.log (Real.log x)-mertensReciprocalConstant =
      (primeLogHarmonic x-Real.log x)/Real.log x -
        ∫ t in Set.Ioi x,mertensErrorKernel t := by
    unfold mertensReciprocalConstant
    linarith [hSplit,hmain,hA]
  have hlocal:|(primeLogHarmonic x-Real.log x)/Real.log x|≤K/Real.log x := by
    rw [abs_div,abs_of_pos hlog]
    exact div_le_div_of_nonneg_right (hError x hx) hlog.le
  have htail:=mertensErrorKernel_tail hError hx
  rw [hE]
  calc
    _ ≤ |(primeLogHarmonic x-Real.log x)/Real.log x|+
        |∫ t in Set.Ioi x,mertensErrorKernel t| := abs_sub _ _
    _ ≤ K/Real.log x+K*(Real.log x)⁻¹ := add_le_add hlocal htail
    _ = _ := by ring

end Erdos1189
