module

public import TuranConvex.ManuscriptPolynomialProfileDecayEnvelope
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators

namespace TuranConvex

/-- The literal ambient radial form of the manuscript's weighted
line norm. A pointwise Taylor remainder with the square-root
of the genuine decay envelope yields integrability and the
uniform strong-H rate. No energy integrability or bound is
assumed. The dimensional constant is independent of R and s. -/
public theorem manuscript_tay_decay_remainder_strong_energy
    (d k : ℕ) (κ C s : ℝ) (hκ : 0≤κ) (hC : 0≤C)
    (R : ℝ → ℂ) (hR : Measurable R)
    (hBound : ∀ t : ℝ, 0≤t →
      ‖R t‖≤C*|s|^(k+1)*Real.sqrt (((1+t)^(d+2))⁻¹)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let e := fun ξ : E => ((1+‖ξ‖)^(d+2))⁻¹
    let A := fun ξ : E => ‖R ‖ξ‖‖^2
    Integrable A ∧
      Real.sqrt (κ*∫ ξ : E, A ξ) ≤
        C*Real.sqrt (κ*∫ ξ : E, e ξ)*|s|^(k+1) := by
  intro E e A
  let D : ℝ := C*|s|^(k+1)
  have hD : 0≤D := mul_nonneg hC (pow_nonneg (abs_nonneg _) _)
  have he : Integrable e := manuscript_polynomial_profile_decay_envelope d
  have he0 (ξ : E) : 0≤e ξ := by dsimp only [e]; positivity
  have hA0 (ξ : E) : 0≤A ξ := sq_nonneg _
  have hAM : Measurable A := ((hR.comp continuous_norm.measurable).norm.pow_const 2)
  have hDom (ξ : E) : A ξ≤D^2*e ξ := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) (hBound ‖ξ‖ (norm_nonneg _)) 2
    change A ξ≤(D*Real.sqrt (e ξ))^2 at hp
    rw [mul_pow,Real.sq_sqrt (he0 ξ)] at hp
    exact hp
  have hM : Integrable (fun ξ : E => D^2*e ξ) := he.const_mul _
  have hAI : Integrable A :=
    hM.mono_nonneg hAM.aestronglyMeasurable
      (ae_of_all _ hA0) (ae_of_all _ hDom)
  have hInt := integral_mono hAI hM hDom
  rw [integral_const_mul] at hInt
  have hK : 0≤κ*∫ ξ : E,e ξ := mul_nonneg hκ (integral_nonneg he0)
  refine ⟨hAI,?_⟩
  calc
    _ ≤ Real.sqrt (κ*(D^2*∫ ξ : E,e ξ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hInt hκ)
    _ = Real.sqrt ((κ*∫ ξ : E,e ξ)*D^2) := by congr 1; ring
    _ = Real.sqrt (κ*∫ ξ : E,e ξ)*D := by
      rw [Real.sqrt_mul hK,Real.sqrt_sq hD]
    _ = _ := by dsimp only [D]; ring

end TuranConvex
