module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import Turan.Standalone.PoissonActualScaleModDomain
import Turan.Standalone.PoissonActualScaleWitnessBridge
import Turan.Standalone.PoissonActualScaleSequenceBridge
import Turan.Standalone.PoissonActualScaleLimitBridge

open MeasureTheory
open scoped ComplexConjugate

namespace TuranLiteralPoisson

public theorem manuscript_literal_forward_test_orthogonality_implies_ae_zero
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume)
    (hOrth : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, Integrable g → MemLp g 2 volume →
      (∫ y, f y * conj (TuranConvex.compareShapeVariation_manuscriptLiteralFourier g y)) = 0) :
    f =ᵐ[volume] 0 :=
  manuscript_actual_poisson_ae_zero_from_correlation_sequence f hf
    (manuscript_actual_poisson_correlation_sequence_from_witnesses f hf
      (@manuscript_actual_poisson_witnesses_from_domain d
        (@manuscript_actual_poisson_modulated_domain d)) hOrth)

end TuranLiteralPoisson
