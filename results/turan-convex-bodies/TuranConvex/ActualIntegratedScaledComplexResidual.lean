module
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

/-- The square residual is integrable and its exact real polarization holds
without assuming integrability of any residual or mixed term beforehand. -/
public theorem actual_integrated_scaled_complex_residual
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f g : X → ℂ)
    (hmf : AEStronglyMeasurable f μ) (hmg : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x => ‖f x‖^2) μ)
    (hg : Integrable (fun x => ‖g x‖^2) μ) (s : ℝ) :
    Integrable (fun x => f x * conj (g x)) μ ∧
    Integrable (fun x => ‖f x-(s:ℂ)*g x‖^2) μ ∧
    (∫ x, ‖f x-(s:ℂ)*g x‖^2 ∂μ) =
      (∫ x, ‖f x‖^2 ∂μ)-2*s*(∫ x, f x*conj (g x) ∂μ).re+
        s^2*(∫ x, ‖g x‖^2 ∂μ) := by
  let P (x : X) := f x * conj (g x)
  let M (x : X) := (‖f x‖^2+‖g x‖^2)/2
  have hM : Integrable M μ := (hf.add hg).div_const 2
  have hmP : AEStronglyMeasurable P μ :=
    hmf.mul (Complex.conjCLE.continuous.comp_aestronglyMeasurable hmg)
  have hP : Integrable P μ := by
    refine hM.mono' hmP (ae_of_all _ fun x => ?_)
    dsimp only [P,M]
    rw [norm_mul,Complex.norm_conj,le_div_iff₀ (zero_lt_two : (0:ℝ)<2)]
    calc
      _ = 2*(‖f x‖*‖g x‖) := mul_comm _ _
      _ = 2*‖f x‖*‖g x‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := two_mul_le_add_sq _ _
  have hRe : Integrable (fun x => (P x).re) μ :=
    Complex.reCLM.integrable_comp hP
  have hpoint (x : X) : ‖f x-(s:ℂ)*g x‖^2 =
      ‖f x‖^2-2*s*(P x).re+s^2*‖g x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_mul,
      Complex.normSq_ofReal,Complex.sq_norm,Complex.sq_norm]
    have hCross : f x * conj ((s:ℂ)*g x) = (s:ℂ)*P x := by
      rw [map_mul,Complex.conj_ofReal]
      dsimp only [P]
      ring
    rw [hCross,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hcross : Integrable (fun x => (2*s)*(P x).re) μ := hRe.const_mul _
  have hquad : Integrable (fun x => s^2*‖g x‖^2) μ := hg.const_mul _
  have hsum : Integrable (fun x => ‖f x‖^2-(2*s)*(P x).re+s^2*‖g x‖^2) μ :=
    (hf.sub hcross).add hquad
  have hres : Integrable (fun x => ‖f x-(s:ℂ)*g x‖^2) μ :=
    hsum.congr (ae_of_all _ fun x => (hpoint x).symm)
  refine ⟨hP,hres,?_⟩
  calc
    _ = ∫ x, ‖f x‖^2-(2*s)*(P x).re+s^2*‖g x‖^2 ∂μ :=
      integral_congr_ae (ae_of_all _ hpoint)
    _ = _ := by
      have hsubI : Integrable (fun x => ‖f x‖^2-(2*s)*(P x).re) μ := hf.sub hcross
      have hAdd : (∫ x, ‖f x‖^2-(2*s)*(P x).re+s^2*‖g x‖^2 ∂μ) =
          (∫ x, ‖f x‖^2-(2*s)*(P x).re ∂μ)+(∫ x,s^2*‖g x‖^2 ∂μ) :=
        integral_add hsubI hquad
      have hSub : (∫ x, ‖f x‖^2-(2*s)*(P x).re ∂μ) =
          (∫ x, ‖f x‖^2 ∂μ)-(∫ x,(2*s)*(P x).re ∂μ) := integral_sub hf hcross
      have hR : (∫ x,(P x).re ∂μ) = (∫ x,P x ∂μ).re := integral_re hP
      rw [hAdd,hSub,integral_const_mul,integral_const_mul,hR]

end TuranConvex
