module
public import TuranConvex.ManuscriptActualC1GeometricQParallelogram
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal
namespace TuranConvex

/-- The literal polarization of the actual C¹ geometric quadratic form,
with the same true normalized Haar measure. -/
@[expose] public noncomputable def manuscript_actual_C1_geometric_B
    (d : ℕ)
    (F H : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→ℝ)
    (G J : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→EuclideanSpace ℝ (Fin (d+1))) : ℝ :=
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ : Measure E := volume
  let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
  let D : ℝ := (d+1:ℕ)
  D/2*(∫ θ,inner ℝ (G θ) (J θ) ∂σ)-
    D^2*((∫ θ,F θ*H θ ∂σ)-(∫ θ,F θ ∂σ)*(∫ θ,H θ ∂σ))

/-- Exact Q of a difference is Q(F)+Q(H) minus twice the genuine
polarization. This is the precise geometric identity needed for the
direct-centre spectral residual. -/
public theorem manuscript_actual_C1_geometric_Q_difference
    (d : ℕ)
    (F H : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→ℝ)
    (G J : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→EuclideanSpace ℝ (Fin (d+1)))
    (hF : Continuous F) (hH : Continuous H) (hG : Continuous G) (hJ : Continuous J) :
    manuscript_actual_C1_geometric_Q d (fun x=>F x-H x) (fun x=>G x-J x) =
      manuscript_actual_C1_geometric_Q d F G+
      manuscript_actual_C1_geometric_Q d H J-
      2*manuscript_actual_C1_geometric_B d F H G J := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let S := sphere (0:E) 1
  let μ : Measure E := volume
  let ν := μ.toSphere
  let σ := (ν univ)⁻¹ • ν
  let D : ℝ := (d+1:ℕ)
  have hν0 : ν univ≠0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ=1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hI (f:S→ℝ) (hf:Continuous f) : Integrable f σ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF2 := hI _ (hF.pow 2)
  have hH2 := hI _ (hH.pow 2)
  have hFH := hI _ (hF.mul hH)
  have hG2 := hI _ (hG.norm.pow 2)
  have hJ2 := hI _ (hJ.norm.pow 2)
  have hGJ := hI _ (hG.inner hJ)
  have hFSq : (∫ x:S,(F x-H x)^2 ∂σ) =
      (∫ x:S,(F x)^2 ∂σ)+(∫ x:S,(H x)^2 ∂σ)-2*(∫ x:S,F x*H x ∂σ) := by
    have hAdd : (∫ x:S,(F x)^2+(H x)^2 ∂σ) = (∫ x:S,(F x)^2 ∂σ)+(∫ x:S,(H x)^2 ∂σ) := integral_add hF2 hH2
    have hSub : (∫ x:S,((F x)^2+(H x)^2)-2*(F x*H x) ∂σ) = (∫ x:S,(F x)^2+(H x)^2 ∂σ)-(∫ x:S,2*(F x*H x) ∂σ) := integral_sub (hF2.add hH2) (hFH.const_mul 2)
    rw [← integral_const_mul,← hAdd,← hSub]
    exact integral_congr_ae (ae_of_all _ fun x=>by ring)
  have hGSq : (∫ x:S,‖G x-J x‖^2 ∂σ) =
      (∫ x:S,‖G x‖^2 ∂σ)+(∫ x:S,‖J x‖^2 ∂σ)-2*(∫ x:S,inner ℝ (G x) (J x) ∂σ) := by
    have hAdd : (∫ x:S,‖G x‖^2+‖J x‖^2 ∂σ) = (∫ x:S,‖G x‖^2 ∂σ)+(∫ x:S,‖J x‖^2 ∂σ) := integral_add hG2 hJ2
    have hSub : (∫ x:S,(‖G x‖^2+‖J x‖^2)-2*(inner ℝ (G x) (J x)) ∂σ) = (∫ x:S,‖G x‖^2+‖J x‖^2 ∂σ)-(∫ x:S,2*(inner ℝ (G x) (J x)) ∂σ) := integral_sub (hG2.add hJ2) (hGJ.const_mul 2)
    rw [← integral_const_mul,← hAdd,← hSub]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by
      change ‖G x-J x‖^2=‖G x‖^2+‖J x‖^2-2*inner ℝ (G x) (J x)
      rw [norm_sub_sq_real]
      ring)
  have hMean : (∫ θ:S,F θ-H θ ∂σ)=(∫ θ:S,F θ ∂σ)-(∫ θ:S,H θ ∂σ) :=
    integral_sub (hI F hF) (hI H hH)
  change D/2*(∫ θ:S,‖G θ-J θ‖^2 ∂σ)-D^2*((∫ θ:S,(F θ-H θ)^2 ∂σ)-
    (∫ θ:S,F θ-H θ ∂σ)^2)=
      D/2*(∫ θ:S,‖G θ‖^2 ∂σ)-D^2*((∫ θ:S,(F θ)^2 ∂σ)-(∫ θ:S,F θ ∂σ)^2)+
      (D/2*(∫ θ:S,‖J θ‖^2 ∂σ)-D^2*((∫ θ:S,(H θ)^2 ∂σ)-(∫ θ:S,H θ ∂σ)^2))-
      2*(D/2*(∫ θ:S,inner ℝ (G θ) (J θ) ∂σ)-
        D^2*((∫ θ:S,F θ*H θ ∂σ)-(∫ θ:S,F θ ∂σ)*(∫ θ:S,H θ ∂σ)))
  rw [hFSq,hGSq,hMean]
  ring

end TuranConvex
