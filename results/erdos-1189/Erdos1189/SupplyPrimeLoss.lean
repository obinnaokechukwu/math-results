module
public import Erdos1189.PrimeInterval
public import Erdos1189.AreaPrimeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

/-- Every fixed ratio prime interval has vanishing reciprocal mass
as its lower endpoint tends to infinity. This applies to each actual
reserved interval (x^d/2,x^d] independently of its exponent. -/
theorem supply_fixed_ratio_prime_bound (β:ℝ) (hβ:1≤β) :
    ∃ C:ℝ,0≤C∧∀ a:ℝ,2≤a→
      (∑ p∈primeListInterval a (β*a),(p:ℝ)⁻¹)≤C/Real.log a := by
  obtain ⟨K,hK,hM⟩:=primeListInterval_reciprocal_error
  refine ⟨Real.log β+2*K,by linarith [Real.log_nonneg hβ],?_⟩
  intro a ha
  have ha0:0<a:=by linarith
  have hb0:0<β:=by linarith
  have hab:a≤β*a:=by nlinarith
  have hla:0<Real.log a:=Real.log_pos (by linarith)
  have hlb:Real.log a≤Real.log (β*a):=Real.log_le_log ha0 hab
  have he:Real.log (Real.log (β*a))-Real.log (Real.log a)
      =Real.log (1+Real.log β/Real.log a):=by
    rw [←Real.log_div (by linarith) hla.ne',Real.log_mul hb0.ne' ha0.ne']
    congr 1
    field_simp; ring
  have hlog:Real.log (1+Real.log β/Real.log a)≤Real.log β/Real.log a:=by
    have hh:0≤Real.log β/Real.log a:=div_nonneg (Real.log_nonneg hβ) hla.le
    have h:=Real.log_le_sub_one_of_pos (show 0<1+Real.log β/Real.log a by linarith)
    linarith
  have hK' := div_le_div_of_nonneg_left hK hla hlb
  have hh:=le_abs_self ((∑ p∈primeListInterval a (β*a),(p:ℝ)⁻¹)-
      (Real.log (Real.log (β*a))-Real.log (Real.log a)))
  have hm:=hM a (β*a) ha hab
  rw [he] at hh hm
  rw [add_div, mul_div_assoc]
  linarith

theorem supply_fixed_ratio_prime_tendsto (β:ℝ) (hβ:1≤β) :
    Tendsto (fun a:ℝ=>∑ p∈primeListInterval a (β*a),(p:ℝ)⁻¹) atTop (𝓝 0) := by
  obtain ⟨C,hC,hB⟩:=supply_fixed_ratio_prime_bound β hβ
  have ht:Tendsto (fun a:ℝ=>C/Real.log a) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun a=>sum_nonneg (fun p hp=>by positivity)))
    ((eventually_ge_atTop (2:ℝ)).mono (fun a ha=>hB a ha))

end Erdos1189
