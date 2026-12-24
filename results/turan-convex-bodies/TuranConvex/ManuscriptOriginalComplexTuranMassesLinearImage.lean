module
public import TuranConvex.ManuscriptActualComplexAndRealTuranMasses
public import TuranConvex.ManuscriptOriginalLinearVolumeTransfer
import TuranConvex.ManuscriptOriginalComplexAdmissibleLinearTransport
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_original_complex_turan_masses_linear_image
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    manuscriptComplexTuranMasses (L '' K) =
      (fun I : ℝ => |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d))| * I) '' manuscriptComplexTuranMasses K := by
  let E := EuclideanSpace ℝ (Fin d)
  let c := |LinearMap.det (L : E →ₗ[ℝ] E)|
  have hc : c ≠ 0 := abs_ne_zero.mpr (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have push (M : E ≃L[ℝ] E) (S : Set E) (I : ℝ) (hI : I ∈ manuscriptComplexTuranMasses S) :
      |LinearMap.det (M : E →ₗ[ℝ] E)| * I ∈ manuscriptComplexTuranMasses (M '' S) := by
    obtain ⟨f,hf,hfI⟩ := hI
    refine ⟨fun x => f (M.symm x),manuscript_original_complex_admissible_linear_transport M S f hf,?_⟩
    rw [manuscript_original_linear_volume_comp_symm_integral M f,hfI,Complex.real_smul,
      ← Complex.ofReal_mul]
  have hBack : L.symm '' (L '' K) = K := by
    rw [Set.image_image]
    have H : L.symm ∘ L = id := funext (fun x => L.symm_apply_apply x)
    change ((L.symm : E → E) ∘ (L : E → E)) '' K = K
    rw [H,Set.image_id]
  have hRec : |LinearMap.det (L.symm : E →ₗ[ℝ] E)| = c⁻¹ := by
    have H : LinearMap.det (L.symm : E →ₗ[ℝ] E) = (LinearMap.det (L : E →ₗ[ℝ] E))⁻¹ :=
      LinearEquiv.det_coe_symm L.toLinearEquiv
    rw [H,abs_inv]
  change manuscriptComplexTuranMasses (L '' K) =
    (fun I : ℝ => c*I) '' manuscriptComplexTuranMasses K
  ext J
  constructor
  · intro hJ
    have H := push L.symm (L '' K) J hJ
    rw [hRec,hBack] at H
    refine ⟨c⁻¹*J,H,?_⟩
    change c*(c⁻¹*J) = J
    rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  · rintro ⟨I,hI,rfl⟩
    exact push L K I hI

end TuranConvex
