module
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_poisson_correlation_joint_integrable
    {d : ℕ} (f k : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : AEStronglyMeasurable f volume)
    (hf₂ : Integrable (fun x => ‖f x‖ ^ 2)) (hk : Integrable k) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      k (p.1 - p.2) * (f p.1 * conj (f p.2))) (volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let S := compareShapeVariation_literalAutocorrelationShear d
  let G (p : E × E) := k (p.1 - p.2) * (f p.1 * conj (f p.2))
  let D (p : E × E) := ‖k p.1‖ * ‖f p.2‖ ^ 2
  let D' (p : E × E) := ‖k p.1‖ * ‖f (p.1+p.2)‖ ^ 2
  let T (p : E × E) := (p.1,p.1+p.2)
  have hT : MeasurePreserving T (μ.prod μ) (μ.prod μ) :=
    measurePreserving_prod_add μ μ
  have hD : Integrable D (μ.prod μ) := hk.norm.mul_prod hf₂
  have hD' : Integrable D' (μ.prod μ) := hT.integrable_comp_of_integrable hD
  have hf' : AEStronglyMeasurable (fun p : E × E => f (p.1+p.2)) (μ.prod μ) :=
    hf.comp_snd.comp_quasiMeasurePreserving hT.quasiMeasurePreserving
  have hGm : AEStronglyMeasurable
      (fun p : E × E => k p.1 * (f (p.1+p.2) * conj (f p.2))) (μ.prod μ) :=
    hk.aestronglyMeasurable.comp_fst.mul (hf'.mul
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.comp_snd))
  have hscaled : Integrable (fun p => (D' p + D p) * (1 / 2 : ℝ)) (μ.prod μ) :=
    (hD'.add hD).mul_const _
  have hsmall : Integrable
      (fun p : E × E => k p.1 * (f (p.1+p.2) * conj (f p.2))) (μ.prod μ) := by
    refine hscaled.mono' hGm (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    change ‖k p.1‖ * (‖f (p.1+p.2)‖ * ‖f p.2‖) ≤
      (‖k p.1‖ * ‖f (p.1+p.2)‖^2 + ‖k p.1‖ * ‖f p.2‖^2) * (1/2 : ℝ)
    rw [← mul_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [sq_nonneg (‖f (p.1+p.2)‖ - ‖f p.2‖)]
  have hfun : G ∘ S = (fun p : E × E => k p.1 * (f (p.1+p.2) * conj (f p.2))) := by
    funext p
    change k ((p.1+p.2)-p.2) * (f (p.1+p.2) * conj (f p.2)) = _
    rw [add_sub_cancel_right]
  apply ((compareShapeVariation_literalAutocorrelationShear_preserving d).integrable_comp_emb
    S.measurableEmbedding).mp
  rw [hfun]
  exact hsmall

end TuranConvex
