module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.CompareShapeVariationSupportPowerFirstOrder
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- Uniform first-order expansion of the actual radial-power angular moment
against the literal directional monomial. Use m=D+n for the numerator and
n=0, m=D for the normalized volume denominator in §6. -/
public theorem manuscript_actual_directional_moment_uniform_first_order
    (d m n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : S) (H F G : S → ℝ), Continuous H → Continuous G →
        ∀ (s B α : ℝ), (∀ θ, H θ = 1 + s*F θ) →
        (∀ θ, |F θ| ≤ B) → (∀ θ, |F θ - G θ| ≤ α) → B*|s| ≤ 1 →
        let W : S → ℝ := fun θ => (inner ℝ (v : E) (θ : E))^n
        |(∫ θ, W θ * (H θ)^m ∂σ) - (∫ θ, W θ ∂σ) -
            ((m : ℝ)*s)*(∫ θ, W θ * G θ ∂σ)| ≤
          (C*B^2*|s|+(m : ℝ)*α)*|s| := by
  intro E μ ν σ S
  obtain ⟨C,hC,hscalar⟩ := compareShapeVariation_supportPowerFirstOrder m
  refine ⟨C,hC,?_⟩
  intro v H F G hHC hGC s B α hH hB hα hs W
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have integrate (g : S → ℝ) (hg : Continuous g) : Integrable g σ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hWC : Continuous W := ((continuous_const : Continuous (fun _ : S => (v : E))).inner
    continuous_subtypeVal).pow n
  have hWb (θ : S) : |W θ| ≤ 1 := by
    have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    have hb := abs_real_inner_le_norm (v : E) (θ : E)
    rw [hv,hθ,mul_one] at hb
    change |(inner ℝ (v : E) (θ : E))^n| ≤ 1
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hb
  let Err := fun θ => W θ * ((H θ)^m - (1+(m : ℝ)*s*G θ))
  let M := (C*B^2*|s|+(m : ℝ)*α)*|s|
  have hErrC : Continuous Err := hWC.mul ((hHC.pow m).sub
    (continuous_const.add (continuous_const.mul hGC)))
  have hErr := integrate Err hErrC
  have hR (θ : S) : |Err θ| ≤ M := by
    have hc := hscalar (H θ) s (F θ) (G θ) B α (hH θ) (hB θ) (hα θ) hs
    change |W θ * ((H θ)^m-(1+(m : ℝ)*s*G θ))| ≤ M
    rw [abs_mul]
    simpa only [one_mul] using
      (mul_le_mul (hWb θ) hc (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1))
  have hMix := integrate _ (hWC.mul (hHC.pow m))
  have hW := integrate _ hWC
  have hWG := integrate _ (hWC.mul hGC)
  have hj : (∫ θ, Err θ ∂σ) = (∫ θ, W θ * (H θ)^m ∂σ) - (∫ θ, W θ ∂σ) -
      ((m : ℝ)*s)*(∫ θ, W θ * G θ ∂σ) := by
    calc
      _ = ∫ θ, W θ * (H θ)^m - W θ - ((m : ℝ)*s)*(W θ * G θ) ∂σ := by
        apply integral_congr_ae
        exact ae_of_all _ fun θ => by
          dsimp only [Err]
          ring
      _ = (∫ θ, W θ*(H θ)^m - W θ ∂σ) -
          (∫ θ, ((m : ℝ)*s)*(W θ*G θ) ∂σ) := by
        have hSub : Integrable (fun θ : S => W θ*(H θ)^m - W θ) σ := hMix.sub hW
        have hScaled : Integrable (fun θ : S => ((m : ℝ)*s)*(W θ*G θ)) σ :=
          hWG.const_mul ((m : ℝ)*s)
        exact integral_sub hSub hScaled
      _ = _ := by
        have hDiff : (∫ θ, W θ*(H θ)^m - W θ ∂σ) =
            (∫ θ, W θ*(H θ)^m ∂σ) - (∫ θ, W θ ∂σ) := integral_sub hMix hW
        have hMult : (∫ θ, ((m : ℝ)*s)*(W θ*G θ) ∂σ) =
            ((m : ℝ)*s)*(∫ θ, W θ*G θ ∂σ) := integral_const_mul _ _
        rw [hDiff,hMult]
  rw [← hj]
  refine abs_integral_le_integral_abs.trans ?_
  have hr := integral_mono hErr.abs (integrable_const M) hR
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hr

end TuranConvex
