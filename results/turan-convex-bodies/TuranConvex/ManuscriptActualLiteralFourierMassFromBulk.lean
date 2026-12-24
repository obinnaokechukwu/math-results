module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing

open Set MeasureTheory
namespace TuranConvex

/-- Exact literal Fourier normalization row of the original boundary formula.
The physical volume integral is provided by the actual signed-polar bulk row. -/
public theorem manuscript_actual_literal_fourier_mass_from_bulk
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : MeasurableSet K) (ξ : EuclideanSpace ℝ (Fin d)) (c I : ℂ) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let fPhys := fun x : E => Complex.exp (Complex.ofReal (-inner ℝ x ξ)*Complex.I)
    (∫ x in K, fPhys x ∂μ)=I →
      compareShapeVariation_manuscriptLiteralFourier (K.indicator (fun _ => c)) ξ=c*I := by
  intro E μ fPhys hBulk
  have hInd (x : E) : fPhys x*K.indicator (fun _ => c) x =
      K.indicator (fun y => c*fPhys y) x := by
    by_cases hx : x∈K
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      exact mul_comm _ _
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  change (∫ x : E, fPhys x*K.indicator (fun _ => c) x ∂μ)=_
  calc
    _ = ∫ x : E, K.indicator (fun y => c*fPhys y) x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hInd)
    _ = ∫ x in K, c*fPhys x ∂μ := integral_indicator hK
    _ = _ := by rw [integral_const_mul,hBulk]

end TuranConvex
