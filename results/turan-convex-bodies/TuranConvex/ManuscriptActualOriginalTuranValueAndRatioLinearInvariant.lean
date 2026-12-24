module
public import TuranConvex.ManuscriptActualComplexAndRealTuranMasses
public import Mathlib.Analysis.Convex.Basic
import TuranConvex.ManuscriptOriginalComplexTuranMassesLinearImage
import TuranConvex.ManuscriptOriginalLinearVolumeTransfer
import TuranConvex.ManuscriptOriginalCompactComplexTuranMassesBounded
import TuranConvex.ManuscriptActualOriginalBodyVolumePositive
import TuranConvex.ManuscriptActualIndicatorCompetitorAttainsBodyVolume
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_actual_original_turan_value_and_ratio_linear_invariant
    {d : ℕ} (L : EuclideanSpace ℝ (Fin (d+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d+1)))
    (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hEven : ∀ x ∈ K, -x ∈ K) (hInt : (interior K).Nonempty) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let c := |LinearMap.det (L : E →ₗ[ℝ] E)|
    manuscriptComplexTuranValue (L '' K) = c * manuscriptComplexTuranValue K ∧
      manuscriptComplexTuranValue (L '' K) / μ.real (L '' K) =
        manuscriptComplexTuranValue K / μ.real K := by
  intro E μ c
  have hc : 0 < c := abs_pos.mpr (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hV : 0 < μ.real K := manuscript_actual_original_body_volume_positive K hK hInt
  have hNe : (manuscriptComplexTuranMasses K).Nonempty := by
    rw [manuscript_actual_complex_and_real_turan_masses_eq K hK]
    exact ⟨μ.real K,manuscript_actual_indicator_competitor_attains_body_volume K hK hConv hEven hV⟩
  have hB := manuscript_original_compact_complex_turan_masses_bounded K hK
  have hMass : manuscriptComplexTuranMasses (L '' K) =
      (fun I : ℝ => c*I) '' manuscriptComplexTuranMasses K :=
    manuscript_original_complex_turan_masses_linear_image L K
  have hValue : manuscriptComplexTuranValue (L '' K) = c*manuscriptComplexTuranValue K := by
    change sSup (manuscriptComplexTuranMasses (L '' K)) = c*sSup (manuscriptComplexTuranMasses K)
    rw [hMass]
    exact ((OrderIso.mulLeft₀ c hc).map_csSup' hNe hB).symm
  have hVol : μ.real (L '' K) = c*μ.real K := manuscript_original_linear_volume_image L K
  refine ⟨hValue,?_⟩
  rw [hValue,hVol,mul_div_mul_left _ _ hc.ne']

end TuranConvex
