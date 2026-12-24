module
public import TuranConvex.LiteralFourierModulation
public import Turan.Standalone.PoissonWeightL2Adapter

open MeasureTheory

namespace TuranLiteralPoisson

public theorem manuscript_modulated_weight_domain
    {d : ℕ} (a : ℝ) (ha : 0 < a) (η : EuclideanSpace ℝ (Fin d))
    (hL1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => (weight a x : ℂ))) :
    let w := fun x : EuclideanSpace ℝ (Fin d) => (weight a x : ℂ)
    let g := TuranConvex.manuscriptLiteralModulate η w
    Integrable g ∧ MemLp g 2 volume :=
  TuranConvex.manuscriptLiteralModulate_domain _ η hL1
    (weight_complex_memLp_two_of_integrable a ha hL1)

end TuranLiteralPoisson
