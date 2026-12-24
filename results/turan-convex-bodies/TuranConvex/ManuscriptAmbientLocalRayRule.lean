module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_ambient_series_local_ray_at_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E → ℂ} {p : FormalMultilinearSeries ℝ E ℂ}
    (hp : HasFPowerSeriesAt Z p 0) (v : E) (h : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Z ((t/h) • v)) 0 =
      ((n.factorial : ℝ)/h^n) • p n (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (h⁻¹ • v)
  have hL (t : ℝ) : L t = (t/h) • v := by
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_smul, div_eq_mul_inv]
  have hcomp : (fun t : ℝ => Z ((t/h) • v)) = Z ∘ L := by
    funext t
    change _ = Z (L t)
    rw [hL]
  have hpL : HasFPowerSeriesAt Z p (L 0) := by
    simpa only [map_zero] using hp
  obtain ⟨radius,hball⟩ := hpL.compContinuousLinearMap (u := L) (x := (0 : ℝ))
  have hScaled :
      iteratedDeriv n (Z ∘ L) 0 = n.factorial • p n (fun _ => h⁻¹ • v) := by
    have ht := hball.factorial_smul (1 : ℝ) n
    have hvec : (L : ℝ → E) ∘ (fun _ : Fin n => (1 : ℝ)) = (fun _ => h⁻¹ • v) := by
      funext j
      change L 1 = _
      rw [hL, one_div]
    simpa only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one,
      one_smul, FormalMultilinearSeries.compContinuousLinearMap_apply, hvec] using ht.symm
  have hScale : p n (fun _ => h⁻¹ • v) = (h⁻¹)^n • p n (fun _ => v) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (p n).map_smul_univ (fun _ : Fin n => h⁻¹) (fun _ => v)
  rw [hcomp,hScaled,hScale,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_pow,← div_eq_mul_inv]

/-- The same actual series at the physical unscaled ray. -/
public theorem manuscript_ambient_series_unscaled_ray_at_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E → ℂ} {p : FormalMultilinearSeries ℝ E ℂ}
    (hp : HasFPowerSeriesAt Z p 0) (v : E) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Z (t • v)) 0 =
      (n.factorial : ℝ) • p n (fun _ => v) := by
  simpa only [div_one, one_pow] using manuscript_ambient_series_local_ray_at_zero hp v 1 n

end TuranConvex
