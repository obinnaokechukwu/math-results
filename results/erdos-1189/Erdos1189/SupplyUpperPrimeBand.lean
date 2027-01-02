module
public import Erdos1189.PrimeInterval
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

/-- True excluded upper prime band, between x^(1/2−η) and sqrt x. -/
theorem supply_upper_prime_band (η:ℝ) (hη:0<η) (hη2:η<1/2) :
    Tendsto (fun x:ℝ=>∑ p∈primeListInterval (x^(1/2-η)) (Real.sqrt x),(p:ℝ)⁻¹)
      atTop (𝓝 (-Real.log (1-2*η))) := by
  obtain ⟨C,hC,hM⟩:=primePowerInterval_reciprocal_error
  have ha:0<1/2-η:=by linarith
  have hb:(1/2-η:ℝ)≤1/2:=by linarith
  have hlog:Real.log ((1/2:ℝ)/(1/2-η))= -Real.log (1-2*η):=by
    have he:(1/2:ℝ)/(1/2-η)=(1-2*η)⁻¹:=by
      field_simp
    rw [he,Real.log_inv]
  have hlim:Tendsto (fun x:ℝ=>C/((1/2-η)*Real.log x)+C/((1/2:ℝ)*Real.log x))
      atTop (𝓝 (0+0)):=by
    have h1:Tendsto (fun x:ℝ=>C/((1/2-η)*Real.log x)) atTop (𝓝 0):=by
      simpa only [div_mul_eq_div_div] using
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
          Tendsto (fun x:ℝ=>(C/(1/2-η))/Real.log x) atTop (𝓝 0))
    have h2:Tendsto (fun x:ℝ=>C/((1/2:ℝ)*Real.log x)) atTop (𝓝 0):=by
      simpa only [div_mul_eq_div_div] using
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
          Tendsto (fun x:ℝ=>(C/(1/2:ℝ))/Real.log x) atTop (𝓝 0))
    exact h1.add h2
  rw [zero_add] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun x=>dist_nonneg)
  · filter_upwards [eventually_gt_atTop (1:ℝ),
      (tendsto_rpow_atTop ha).eventually_ge_atTop 2] with x hx hxa
    rw [Real.dist_eq,Real.sqrt_eq_rpow]
    have h:=hM (1/2-η) (1/2) x ha hb hx hxa
    rw [hlog] at h
    exact h

end Erdos1189
