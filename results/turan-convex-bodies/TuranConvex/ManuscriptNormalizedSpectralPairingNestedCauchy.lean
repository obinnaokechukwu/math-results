module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace TuranConvex

private theorem manuscript_real_spectral_cross_Cauchy
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, (f x * conj (g x)).re ∂μ| ≤
      Real.sqrt (∫ x, ‖f x‖^2 ∂μ) * Real.sqrt (∫ x, ‖g x‖^2 ∂μ) := by
  have hProd : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
  have hPt (x : X) : |(f x * conj (g x)).re| ≤ ‖f x‖ * ‖g x‖ := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, Complex.norm_conj]
  have hMeas : AEStronglyMeasurable (fun x => (f x * conj (g x)).re) μ :=
    Complex.continuous_re.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable))
  have hCross : Integrable (fun x => (f x * conj (g x)).re) μ :=
    hProd.mono' hMeas (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hPt x)
  have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (show MemLp f (ENNReal.ofReal (2 : ℝ)) μ from by rwa [hp])
    (show MemLp g (ENNReal.ofReal (2 : ℝ)) μ from by rwa [hp])
  calc
    _ ≤ ∫ x, |(f x * conj (g x)).re| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := integral_mono hCross.abs hProd hPt
    _ ≤ _ := by simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hCS

/-- The two successive Cauchy–Schwarz inequalities of the L baseline, with the
same normalized inner measure factor in signed pairing and both energies. -/
public theorem manuscript_normalized_spectral_pairing_nested_Cauchy
    {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] (ω : Measure S) (μ : Measure X)
    (f g : S → X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hRows : ∀ᵐ θ ∂ω, MemLp (f θ) 2 μ ∧ MemLp (g θ) 2 μ) :
    let A := fun θ => k * ∫ x, ‖f θ x‖^2 ∂μ
    let B := fun θ => k * ∫ x, ‖g θ x‖^2 ∂μ
    let W := fun θ => k * ∫ x, (f θ x * conj (g θ x)).re ∂μ
    Integrable A ω → Integrable B ω → Integrable W ω →
      |∫ θ, W θ ∂ω| ≤ Real.sqrt (∫ θ, A θ ∂ω) * Real.sqrt (∫ θ, B θ ∂ω) := by
  intro A B W hA hB hW
  have hAn (θ : S) : 0 ≤ A θ := mul_nonneg hk (integral_nonneg fun x => sq_nonneg _)
  have hBn (θ : S) : 0 ≤ B θ := mul_nonneg hk (integral_nonneg fun x => sq_nonneg _)
  let a := fun θ => Real.sqrt (A θ)
  let b := fun θ => Real.sqrt (B θ)
  have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  have hL2 (F : S → ℝ) (hF : Integrable F ω) (hFn : ∀ θ, 0 ≤ F θ) :
      MemLp (fun θ => Real.sqrt (F θ)) 2 ω := by
    have hMs := Real.continuous_sqrt.comp_aestronglyMeasurable hF.aestronglyMeasurable
    apply (integrable_norm_rpow_iff hMs (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ∞)).mp
    rw [h2r]
    exact hF.congr (ae_of_all _ fun θ => by
      change F θ = ‖Real.sqrt (F θ)‖ ^ (2 : ℝ)
      rw [Real.rpow_two,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hFn θ)])
  have ha : MemLp a 2 ω := hL2 A hA hAn
  have hb : MemLp b 2 ω := hL2 B hB hBn
  have hP : ∀ᵐ θ ∂ω, |W θ| ≤ a θ * b θ := by
    filter_upwards [hRows] with θ hθ
    change |k * ∫ x, (f θ x * conj (g θ x)).re ∂μ| ≤ _
    rw [abs_mul,abs_of_nonneg hk]
    calc
      _ ≤ k * (Real.sqrt (∫ x, ‖f θ x‖^2 ∂μ) * Real.sqrt (∫ x, ‖g θ x‖^2 ∂μ)) :=
        mul_le_mul_of_nonneg_left
          (manuscript_real_spectral_cross_Cauchy μ (f θ) (g θ) hθ.1 hθ.2) hk
      _ = _ := by
        change _ = Real.sqrt (k * ∫ x, ‖f θ x‖^2 ∂μ) * Real.sqrt (k * ∫ x, ‖g θ x‖^2 ∂μ)
        rw [Real.sqrt_mul hk,Real.sqrt_mul hk]
        symm
        calc
          _ = (Real.sqrt k * Real.sqrt k) *
              (Real.sqrt (∫ x, ‖f θ x‖^2 ∂μ) * Real.sqrt (∫ x, ‖g θ x‖^2 ∂μ)) :=
            mul_mul_mul_comm _ _ _ _
          _ = _ := by rw [Real.mul_self_sqrt hk]
  have hAB : Integrable (fun θ => a θ * b θ) ω := ha.integrable_mul hb
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ω) Real.HolderConjugate.two_two
    (ae_of_all ω fun θ => Real.sqrt_nonneg (A θ)) (ae_of_all ω fun θ => Real.sqrt_nonneg (B θ))
    (show MemLp a (ENNReal.ofReal (2 : ℝ)) ω from by rwa [hp])
    (show MemLp b (ENNReal.ofReal (2 : ℝ)) ω from by rwa [hp])
  have hSqA (θ : S) : a θ ^ (2 : ℝ) = A θ := by
    rw [Real.rpow_two]
    exact Real.sq_sqrt (hAn θ)
  have hSqB (θ : S) : b θ ^ (2 : ℝ) = B θ := by
    rw [Real.rpow_two]
    exact Real.sq_sqrt (hBn θ)
  have hIntA : (∫ θ, a θ ^ (2 : ℝ) ∂ω) = ∫ θ, A θ ∂ω :=
    integral_congr_ae (ae_of_all _ hSqA)
  have hIntB : (∫ θ, b θ ^ (2 : ℝ) ∂ω) = ∫ θ, B θ ∂ω :=
    integral_congr_ae (ae_of_all _ hSqB)
  change (∫ θ, a θ * b θ ∂ω) ≤
    (∫ θ, a θ ^ (2 : ℝ) ∂ω) ^ (1 / (2 : ℝ)) *
      (∫ θ, b θ ^ (2 : ℝ) ∂ω) ^ (1 / (2 : ℝ)) at hCS
  rw [hIntA,hIntB] at hCS
  calc
    _ ≤ ∫ θ, |W θ| ∂ω := abs_integral_le_integral_abs

    _ ≤ ∫ θ, a θ * b θ ∂ω := integral_mono_ae hW.abs hAB hP
    _ ≤ _ := by simpa only [← Real.sqrt_eq_rpow] using hCS

end TuranConvex
