module
public import TuranConvex.ManuscriptPwsRealBasisRegularizer
public import TuranConvex.ManuscriptPwsAxisWeightIntegral

open MeasureTheory
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_real_basis_weight_integrable
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ∏ j, manuscript_pws_axis_weight (b.repr x j)) := by
  let A : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    b.measurableEquiv.trans (TuranLiteralPoisson.poissonCoordinates d)
  have hA : MeasurePreserving A volume volume :=
    (TuranLiteralPoisson.poissonCoordinates_measurePreserving d).comp
      b.measurePreserving_measurableEquiv
  exact (hA.integrable_comp_emb A.measurableEmbedding).2
    (manuscript_pws_axis_weight_product_integrable (d := d))

public theorem manuscript_pws_real_basis_regularized_integrable_from_envelope
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : StronglyMeasurable f)
    (C : ℝ)
    (hbound : ∀ x, ‖manuscript_pws_real_basis_regularizer b ε x * f x‖ ≤
      C * ∏ j, manuscript_pws_axis_weight (b.repr x j)) :
    Integrable (fun x => manuscript_pws_real_basis_regularizer b ε x * f x) :=
  ((manuscript_pws_real_basis_weight_integrable b).const_mul C).mono'
    ((manuscript_pws_real_basis_regularizer_continuous b ε).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (ae_of_all _ hbound)

end TuranConvex
