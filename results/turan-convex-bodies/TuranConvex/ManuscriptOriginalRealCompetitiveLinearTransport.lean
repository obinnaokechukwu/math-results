module
public import TuranConvex.ManuscriptRealTuranAdmissible
public import TuranConvex.ManuscriptOriginalLinearVolumeTransfer
import TuranConvex.ManuscriptOriginalRealAdmissibleLinearTransport

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_original_real_competitive_linear_transport
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ManuscriptRealTuranAdmissible K f)
    (hMass : (volume : Measure (EuclideanSpace ℝ (Fin d))).real K ≤ ∫ x, f x) :
    ManuscriptRealTuranAdmissible (L '' K) (fun x => f (L.symm x)) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (L '' K) ≤ ∫ x, f (L.symm x) := by
  refine ⟨manuscript_original_real_admissible_linear_transport L K f hf,?_⟩
  rw [manuscript_original_linear_volume_image L K,
    manuscript_original_linear_volume_comp_symm_integral L f,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hMass (abs_nonneg _)

end TuranConvex
