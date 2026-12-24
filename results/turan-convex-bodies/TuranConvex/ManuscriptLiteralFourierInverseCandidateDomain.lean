module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_integrable_conj
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (h : Integrable f μ) : Integrable (fun x => conj (f x)) μ :=
  h.norm.mono' (Complex.conjCLE.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun x => le_of_eq (Complex.norm_conj (f x)))

public theorem manuscript_Lp2_conj_memLp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (h : MemLp f 2 μ) : MemLp (fun x => conj (f x)) 2 μ :=
  h.congr_norm
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun x => (Complex.norm_conj (f x)).symm)

public theorem manuscript_literal_normalized_inverse_candidate_memLp
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (h : MemLp (compareShapeVariation_manuscriptLiteralFourier (fun ξ => conj (f ξ))) 2 volume) :
    MemLp (fun x => (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
      conj (compareShapeVariation_manuscriptLiteralFourier (fun ξ => conj (f ξ)) x)) 2 volume :=
  (manuscript_Lp2_conj_memLp h).const_mul _

end TuranConvex
