module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualAmbientLiteralFourierInversionPointwise
import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_ambient_fourier_L1_controls_uniform_distance
    {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hfC : Continuous f) (hgC : Continuous g) (hfI : Integrable f) (hgI : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hF : Integrable (compareShapeVariation_manuscriptLiteralFourier f))
    (hG : Integrable (compareShapeVariation_manuscriptLiteralFourier g)) :
    ∀ x, ‖f x-g x‖ ≤ ((2*Real.pi)^d)⁻¹ *
      ∫ ξ, ‖compareShapeVariation_manuscriptLiteralFourier f ξ -
        compareShapeVariation_manuscriptLiteralFourier g ξ‖ := by
  intro x
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := ((2*Real.pi)^d)⁻¹
  let K := fun ξ : E => Complex.exp ((↑(inner ℝ ξ x) : ℂ)*Complex.I)
  let F := compareShapeVariation_manuscriptLiteralFourier f
  let G := compareShapeVariation_manuscriptLiteralFourier g
  let W := fun ξ : E => K ξ*(F ξ-G ξ)
  have ha : 0 ≤ a := inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hKnorm (ξ : E) : ‖K ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hDom (ξ : E) (c : ℂ) : ‖K ξ*c‖ = ‖c‖ := by
    rw [Complex.norm_mul,hKnorm,one_mul]
  have hFI : Integrable (fun ξ : E => K ξ*F ξ) := hF.mono
    (hK.aestronglyMeasurable.mul hF.aestronglyMeasurable) (ae_of_all _ fun ξ => (hDom ξ _).le)
  have hGI : Integrable (fun ξ : E => K ξ*G ξ) := hG.mono
    (hK.aestronglyMeasurable.mul hG.aestronglyMeasurable) (ae_of_all _ fun ξ => (hDom ξ _).le)
  have hf := manuscript_actual_ambient_literal_fourier_inversion_pointwise f hfC hfI hf₂ hF x
  have hg := manuscript_actual_ambient_literal_fourier_inversion_pointwise g hgC hgI hg₂ hG x
  change f x = (a : ℂ)*∫ ξ : E, K ξ*F ξ at hf
  change g x = (a : ℂ)*∫ ξ : E, K ξ*G ξ at hg
  have hD : f x-g x = (a : ℂ)*∫ ξ : E, W ξ := by
    rw [hf,hg,← mul_sub,← integral_sub hFI hGI]
    apply congrArg (fun c : ℂ => (a : ℂ)*c)
    exact integral_congr_ae (ae_of_all _ fun ξ => (mul_sub (K ξ) (F ξ) (G ξ)).symm)
  change ‖f x-g x‖ ≤ a * ∫ ξ : E, ‖F ξ-G ξ‖
  rw [hD,Complex.norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm W).trans ?_) ha
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun ξ => hDom ξ (F ξ-G ξ)))

end TuranConvex
