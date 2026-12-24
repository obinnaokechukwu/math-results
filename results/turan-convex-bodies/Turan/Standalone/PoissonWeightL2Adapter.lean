module
public import Turan.Standalone.PoissonWeightUnitBound
public import TuranConvex.ManuscriptIntegrableUnitBoundLp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory

namespace TuranLiteralPoisson

public theorem weight_complex_memLp_two_of_integrable {d : ℕ} (a : ℝ) (ha : 0 < a)
    (hL1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => (weight a x : ℂ))) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) => (weight a x : ℂ)) 2 volume :=
  TuranConvex.manuscript_integrable_unit_bound_memLp_two
    (fun x => (weight a x : ℂ)) hL1 (weight_complex_norm_le_one a ha)

end TuranLiteralPoisson
