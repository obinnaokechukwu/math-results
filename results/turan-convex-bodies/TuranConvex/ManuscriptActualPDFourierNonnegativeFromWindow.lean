module
public import TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TuranConvex.ManuscriptPositiveDefiniteAutocorrelationTest
import TuranConvex.CompareShapeVariationLiteralAutocorrelationL2Bound
import TuranConvex.CompareShapeVariationLiteralAutocorrelationL2Continuous
import Turan.Standalone.PoissonWeight
import TuranConvex.ManuscriptActualEuclideanPositiveDilationIntegral
import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace TuranConvex
open TuranLiteralPoisson

public theorem manuscript_actual_PD_Fourier_nonnegative_from_window
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (hfI : Integrable f)
    (hf0 : f 0 = 1) (hPD : ManuscriptRealPositiveDefinite f)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρM : Measurable ρ) (hρI : Integrable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρMass : 0 < ∫ x, ρ x)
    (hρ₂ : MemLp (fun x => (ρ x : ℂ)) 2 volume)
    (hρEnergy : 0 < ∫ x, ‖(ρ x : ℂ)‖^2)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ)) ξ).re := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let a := poissonScale
  let B := ∫ x : E, ‖(ρ x : ℂ)‖^2
  let R := compareShapeVariation_literalAutocorrelation (fun x => (ρ x : ℂ))
  let A := fun z : E => ∫ y : E, ρ (y+z)*ρ y
  have hEqA : A = fun z => (R z).re := by
    funext z
    change (∫ y : E, ρ (y+z)*ρ y) = (∫ y : E, ((ρ (y+z) : ℝ) : ℂ)*conj (ρ y : ℂ)).re
    simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]
  obtain ⟨hR0,hRB⟩ := compareShapeVariation_literalAutocorrelation_l2_bound
    (fun x => (ρ x : ℂ)) hρ₂
  have hAC : Continuous A := hEqA.symm ▸ Complex.continuous_re.comp
    (compareShapeVariation_literalAutocorrelation_l2_continuous (fun x => (ρ x : ℂ)) hρ₂)
  have hA0 : A 0 = B := by
    rw [congrFun hEqA 0]
    change (R 0).re = _
    calc
      (R 0).re = ((B : ℂ)).re := congrArg Complex.re (show R 0 = (B : ℂ) from hR0)
      _ = B := Complex.ofReal_re B
  have hAB (z : E) : ‖A z‖ ≤ B := by
    rw [congrFun hEqA z]
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hRB z)
  let W := fun z : E => ((f z : ℂ)*Complex.exp ((↑(-inner ℝ z ξ) : ℂ)*Complex.I)).re
  have hWC : Continuous W := by dsimp [W]; fun_prop
  have hWB (z : E) : ‖W z‖ ≤ ‖f z‖ := by
    change ‖((f z : ℂ)*Complex.exp ((↑(-inner ℝ z ξ) : ℂ)*Complex.I)).re‖ ≤ ‖f z‖
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [Complex.norm_mul,Complex.norm_real,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hPos (n : ℕ) : 0 ≤ ∫ z : E, W z * A (a n • z) := by
    have hAn : 0 < a n := poissonScale_pos_tendsto.1 n
    let ρn := fun x : E => ρ (a n • x)
    have hDil := manuscript_actual_euclidean_positive_dilation_integral ρ (a n) hAn
    have hM : Measurable ρn := hρM.comp (continuous_const_smul (a n)).measurable
    have hI : Integrable ρn := hDil.2 hρI
    have hMass : 0 < ∫ x : E, ρn x := by
      change 0 < ∫ x : E, ρ (a n • x)
      rw [hDil.1]
      exact mul_pos (inv_pos.mpr (pow_pos hAn d)) hρMass
    have hScale (z : E) : (∫ y : E, ρn (y+z)*ρn y) = ((a n)^d)⁻¹ * A (a n • z) := by
      let L := fun y : E => ρ (y+a n • z)*ρ y
      change (∫ y : E, ρ (a n • (y+z))*ρ (a n • y)) = _
      rw [show (fun y : E => ρ (a n • (y+z))*ρ (a n • y)) = fun y => L (a n • y) from
        funext fun y => by simp only [L,smul_add]]
      exact (manuscript_actual_euclidean_positive_dilation_integral L (a n) hAn).1
    have H := manuscript_positive_definite_autocorrelation_test f hf hf0 hPD
      ρn hM hI (fun x => hρ0 (a n • x)) hMass ξ
    change 0 ≤ ∫ z : E, W z * (∫ y : E, ρn (y+z)*ρn y) at H
    simp_rw [hScale] at H
    have HE : (∫ z : E, W z * (((a n)^d)⁻¹ * A (a n • z))) =
        ((a n)^d)⁻¹ * ∫ z : E, W z * A (a n • z) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all μ (fun _ => mul_left_comm _ _ _))
    rw [HE] at H
    exact nonneg_of_mul_nonneg_right H (inv_pos.mpr (pow_pos hAn d))
  have hLim : Tendsto (fun n => ∫ z : E, W z * A (a n • z)) atTop
      (𝓝 (∫ z : E, W z * B)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖*B)
      (fun n => (hWC.mul (hAC.comp (continuous_const_smul (a n)))).aestronglyMeasurable)
      (hfI.norm.mul_const B) ?_ ?_
    · intro n
      exact ae_of_all μ fun z => by
        rw [norm_mul]
        exact mul_le_mul (hWB z) (hAB (a n • z)) (norm_nonneg _) (norm_nonneg _)
    · exact ae_of_all μ fun z => by
        have hS := poissonScale_pos_tendsto.2.smul_const z
        rw [zero_smul] at hS
        have H := (hAC.continuousAt.tendsto.comp hS).const_mul (W z)
        rw [hA0] at H
        exact H
  have hLim0 : 0 ≤ ∫ z : E, W z * B := ge_of_tendsto' hLim hPos
  rw [integral_mul_const] at hLim0
  have hW0 : 0 ≤ ∫ z : E, W z := nonneg_of_mul_nonneg_left hLim0 hρEnergy
  have hId : (∫ z : E, W z) =
      (compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ)) ξ).re := by
    let G := fun z : E => Complex.exp ((↑(-inner ℝ z ξ) : ℂ)*Complex.I)*(f z : ℂ)
    have hGI : Integrable G := hfI.norm.mono'
      ((by fun_prop : Continuous G).aestronglyMeasurable) (ae_of_all μ fun z => by
        change ‖Complex.exp ((↑(-inner ℝ z ξ) : ℂ)*Complex.I)*(f z : ℂ)‖ ≤ ‖f z‖
        rw [Complex.norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real])
    change (∫ z : E, W z) = (∫ z : E, G z).re
    calc
      _ = ∫ z : E, (G z).re := integral_congr_ae (ae_of_all μ fun z => congrArg Complex.re (mul_comm _ _))
      _ = _ := Complex.reCLM.integral_comp_comm hGI
  rwa [← hId]

end TuranConvex
