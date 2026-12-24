module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory
open scoped Topology

namespace TuranConvex

public theorem compareShapeVariation_literalFourier_continuous_bounded
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f) :
    Continuous (compareShapeVariation_manuscriptLiteralFourier f) ∧
    ∀ ξ, ‖compareShapeVariation_manuscriptLiteralFourier f ξ‖ ≤ ∫ x, ‖f x‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let K (ξ x : E) : ℂ := Complex.exp ((↑(-inner ℝ x ξ) : ℂ) * Complex.I)
  have hnorm (ξ x : E) : ‖K ξ x * f x‖ = ‖f x‖ := by
    rw [norm_mul, show ‖K ξ x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  have hx (ξ : E) : Continuous (K ξ) := by
    unfold K
    fun_prop
  have hξ (x : E) : Continuous (fun ξ => K ξ x * f x) := by
    unfold K
    fun_prop
  constructor
  · rw [continuous_iff_seqContinuous]
    intro u ξ hu
    exact tendsto_integral_of_dominated_convergence
      (F := fun n x => K (u n) x * f x) (f := fun x => K ξ x * f x)
      (fun x => ‖f x‖)
      (fun n => (hx (u n)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      hf.norm (fun n => ae_of_all _ fun x => (hnorm (u n) x).le)
      (ae_of_all _ fun x => ((hξ x).tendsto ξ).comp hu)
  · intro ξ
    change ‖∫ x, K ξ x * f x‖ ≤ _
    simpa only [hnorm] using (norm_integral_le_integral_norm (f := fun x => K ξ x * f x))
end TuranConvex
