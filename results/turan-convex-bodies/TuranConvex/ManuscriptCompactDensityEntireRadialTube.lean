module
public import TuranConvex.ManuscriptScalarFourierCompactDensityParityFactors
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptRadialBilinearAnalyticComposition
import TuranConvex.ManuscriptRadialBilinearSquareRoot
import TuranConvex.ManuscriptScalarFourierCompactDensityTube
import TuranConvex.ManuscriptOddSquareFactorTube
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

open MeasureTheory Set
open scoped BigOperators
open FormalMultilinearSeries

namespace TuranConvex

/-- The exact even and odd entire radial expressions of the compact
density. Odd retains a linear coordinate prefactor in the sharp tube. -/
public theorem manuscript_compact_density_entire_radial_tube
    (d : ℕ) (μ : Measure ℝ) (ρ : ℝ → ℂ) (hρ : Integrable ρ μ)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ 1) :
    let f := fun w : ℂ => ∫ x, ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*w) ∂μ
    let c := manuscript_scalar_fourier_moment_coefficient μ ρ
    let A := ofScalarsSum (E := ℂ) (fun n => c (2*n))
    let D := ofScalarsSum (E := ℂ) (fun n => c (2*n+1))
    let Q := fun z : Fin d → ℂ => ∑ j : Fin d, (z j)^2
    let Z := fun (x y : EuclideanSpace ℝ (Fin d)) (j : Fin d) =>
      (x j:ℂ) + Complex.I*(y j:ℂ)
    ((∀ w, f (-w) = f w) →
      AnalyticOnNhd ℂ (fun z => A (Q z)) univ ∧
      ∀ x y, ‖A (Q (Z x y))‖ ≤ (∫ x, ‖ρ x‖ ∂μ)*Real.exp ‖y‖) ∧
    ((∀ w, f (-w) = -f w) →
      (∀ k : Fin d, AnalyticOnNhd ℂ (fun z => z k * D (Q z)) univ) ∧
      ∃ C ≥ (0:ℝ), ∀ (k : Fin d) x y,
        ‖(Z x y) k * D (Q (Z x y))‖ ≤ C*(1+‖Z x y‖)*Real.exp ‖y‖) := by
  let f := fun w : ℂ => ∫ x, ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*w) ∂μ
  let c := manuscript_scalar_fourier_moment_coefficient μ ρ
  let A := ofScalarsSum (E := ℂ) (fun n => c (2*n))
  let D := ofScalarsSum (E := ℂ) (fun n => c (2*n+1))
  let Q := fun z : Fin d → ℂ => ∑ j : Fin d, (z j)^2
  let Z := fun (x y : EuclideanSpace ℝ (Fin d)) (j : Fin d) =>
    (x j:ℂ) + Complex.I*(y j:ℂ)
  let M := ∫ x, ‖ρ x‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hFac := manuscript_scalar_fourier_compact_density_parity_factors μ ρ hρ hsupp
  have hTube (w : ℂ) : ‖f w‖ ≤ M*Real.exp |w.im| :=
    manuscript_scalar_fourier_compact_density_tube μ ρ hρ hsupp w
  have hRoot (x y : EuclideanSpace ℝ (Fin d)) :
      ∃ w : ℂ, w^2 = Q (Z x y) ∧ |w.im| ≤ ‖y‖ := by
    let w := (Q (Z x y)) ^ ((2:ℂ)⁻¹)
    have hw : w^2 = Q (Z x y) :=
      Complex.cpow_nat_inv_pow _ (n := 2) two_ne_zero
    exact ⟨w,hw,manuscript_radial_bilinear_square_root_imaginary_bound x y w hw⟩
  constructor
  · intro he
    obtain ⟨hEq,hAna⟩ := hFac.1 he
    refine ⟨(manuscript_radial_bilinear_analytic_compositions A A hAna hAna).1,?_⟩
    intro x y
    obtain ⟨w,hw,hIm⟩ := hRoot x y
    have hAeval : A (Q (Z x y)) = f w := by
      rw [← hw]
      exact (hEq w).symm
    calc
      ‖A (Q (Z x y))‖ = ‖f w‖ := congrArg (fun v : ℂ => ‖v‖) hAeval
      _ ≤ M * Real.exp ‖y‖ :=
        (hTube w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hIm) hM)
  · intro ho
    obtain ⟨hEq,hAna⟩ := hFac.2 ho
    have hDcont : Continuous D := continuousOn_univ.mp hAna.continuousOn
    obtain ⟨C,hC,hOdd⟩ := manuscript_odd_square_factor_tube f D M hDcont hEq hTube
    refine ⟨(manuscript_radial_bilinear_analytic_compositions D D hAna hAna).2,C,hC,?_⟩
    intro k x y
    obtain ⟨w,hw,hIm⟩ := hRoot x y
    have hDval : ‖D (Q (Z x y))‖ ≤ C*Real.exp ‖y‖ := by
      rw [← hw]
      exact (hOdd w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hIm) hC)
    have hk : ‖(Z x y) k‖ ≤ 1+‖Z x y‖ :=
      (norm_le_pi_norm (Z x y) k).trans (le_add_of_nonneg_left zero_le_one)
    rw [norm_mul]
    calc
      _ ≤ (1+‖Z x y‖)*(C*Real.exp ‖y‖) :=
        mul_le_mul hk hDval (norm_nonneg _) (add_nonneg zero_le_one (norm_nonneg _))
      _ = _ := by ac_rfl

end TuranConvex
