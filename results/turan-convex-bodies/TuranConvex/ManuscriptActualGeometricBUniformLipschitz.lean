module
public import TuranConvex.ManuscriptActualC1GeometricQDifference
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- The actual geometric polarization is uniformly continuous in its
second support and tangent field with the first field fixed. The literal
Haar measure has mass one, so both the pointwise covariance and
tangent pairing yield explicit constants. -/
public theorem manuscript_actual_geometric_B_uniform_lipschitz
    (d : ℕ)
    (F H H₀ : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→ℝ)
    (G J J₀ : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→EuclideanSpace ℝ (Fin (d+1)))
    (hF : Continuous F) (hH : Continuous H) (hH₀ : Continuous H₀)
    (hG : Continuous G) (hJ : Continuous J) (hJ₀ : Continuous J₀)
    (B M δF δG : ℝ) (hB:0≤B) (hM:0≤M)
    (hFb:∀ θ,|F θ|≤B) (hGb:∀ θ,‖G θ‖≤M)
    (hHd:∀ θ,|H θ-H₀ θ|≤δF) (hJd:∀ θ,‖J θ-J₀ θ‖≤δG) :
    let D : ℝ := d+1
    |manuscript_actual_C1_geometric_B d F H G J-
      manuscript_actual_C1_geometric_B d F H₀ G J₀| ≤
        D/2*M*δG+2*D^2*B*δF := by
  intro D
  let E := EuclideanSpace ℝ (Fin (d+1))
  let S := sphere (0:E) 1
  let μ : Measure E := volume
  let ν := μ.toSphere
  let σ := (ν univ)⁻¹ • ν
  have hν0 : ν univ≠0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ=1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hI (f:S→ℝ) (hf:Continuous f) : Integrable f σ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBound (f:S→ℝ) (hf:Continuous f) (C:ℝ) (hc:∀ θ,|f θ|≤C) :
      |∫ θ:S,f θ ∂σ|≤C := by
    calc
      _ ≤ ∫ θ:S,|f θ| ∂σ := abs_integral_le_integral_abs
      _ ≤ ∫ _θ:S,C ∂σ :=
        integral_mono (hI _ hf.abs) (integrable_const _) hc
      _ = C := by rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have hMeanF : |∫ θ:S,F θ ∂σ|≤B := hBound F hF B hFb
  have hMeanHd : |∫ θ:S,H θ-H₀ θ ∂σ|≤δF := hBound _ (hH.sub hH₀) _ hHd
  have hCov : |∫ θ:S,F θ*(H θ-H₀ θ) ∂σ|≤B*δF := by
    apply hBound _ (hF.mul (hH.sub hH₀))
    intro θ
    change |F θ*(H θ-H₀ θ)|≤B*δF
    rw [abs_mul]
    exact mul_le_mul (hFb θ) (hHd θ) (abs_nonneg _) hB
  have hGrad : |∫ θ:S,inner ℝ (G θ) (J θ-J₀ θ) ∂σ|≤M*δG := by
    apply hBound _ (hG.inner (hJ.sub hJ₀))
    intro θ
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hGb θ) (hJd θ) (norm_nonneg _) hM)
  have hFsub : (∫ θ:S,F θ*H θ ∂σ)-(∫ θ:S,F θ*H₀ θ ∂σ)=
      ∫ θ:S,F θ*(H θ-H₀ θ) ∂σ := by
    have hi : (∫ θ:S,F θ*H θ-F θ*H₀ θ ∂σ)=
        (∫ θ:S,F θ*H θ ∂σ)-(∫ θ:S,F θ*H₀ θ ∂σ) :=
      integral_sub (hI _ (hF.mul hH)) (hI _ (hF.mul hH₀))
    rw [← hi]
    exact integral_congr_ae (ae_of_all _ (fun θ=>by ring))
  have hGsub : (∫ θ:S,inner ℝ (G θ) (J θ) ∂σ)-
      (∫ θ:S,inner ℝ (G θ) (J₀ θ) ∂σ)=∫ θ:S,inner ℝ (G θ) (J θ-J₀ θ) ∂σ := by
    have hi : (∫ θ:S,inner ℝ (G θ) (J θ)-inner ℝ (G θ) (J₀ θ) ∂σ)=
      (∫ θ:S,inner ℝ (G θ) (J θ) ∂σ)-(∫ θ:S,inner ℝ (G θ) (J₀ θ) ∂σ) :=
      integral_sub (hI _ (hG.inner hJ)) (hI _ (hG.inner hJ₀))
    rw [← hi]
    exact integral_congr_ae (ae_of_all _ (fun θ=> (inner_sub_right _ _ _).symm))
  have hMeanSub : (∫ θ:S,H θ ∂σ)-(∫ θ:S,H₀ θ ∂σ)=∫ θ:S,H θ-H₀ θ ∂σ :=
    (integral_sub (hI H hH) (hI H₀ hH₀)).symm
  have hD:0≤D := by dsimp only [D]; positivity
  have hEq : manuscript_actual_C1_geometric_B d F H G J-
      manuscript_actual_C1_geometric_B d F H₀ G J₀ =
      D/2*((∫ θ:S,inner ℝ (G θ) (J θ) ∂σ)-(∫ θ:S,inner ℝ (G θ) (J₀ θ) ∂σ))-
        D^2*(((∫ θ:S,F θ*H θ ∂σ)-(∫ θ:S,F θ*H₀ θ ∂σ))-
          (∫ θ:S,F θ ∂σ)*((∫ θ:S,H θ ∂σ)-(∫ θ:S,H₀ θ ∂σ))) := by
    unfold manuscript_actual_C1_geometric_B
    change ((↑(d+1:ℕ):ℝ)/2*(∫ θ:S,inner ℝ (G θ) (J θ) ∂σ)-
      (↑(d+1:ℕ):ℝ)^2*((∫ θ:S,F θ*H θ ∂σ)-(∫ θ:S,F θ ∂σ)*(∫ θ:S,H θ ∂σ)))-
      ((↑(d+1:ℕ):ℝ)/2*(∫ θ:S,inner ℝ (G θ) (J₀ θ) ∂σ)-
      (↑(d+1:ℕ):ℝ)^2*((∫ θ:S,F θ*H₀ θ ∂σ)-(∫ θ:S,F θ ∂σ)*(∫ θ:S,H₀ θ ∂σ)))=_
    have hDD : (↑(d+1:ℕ):ℝ)=D := by simp [D]
    rw [hDD]
    ring
  rw [hEq,hFsub,hGsub,hMeanSub]
  calc
    _ ≤ |D/2*(∫ θ:S,inner ℝ (G θ) (J θ-J₀ θ) ∂σ)|+
      |D^2*((∫ θ:S,F θ*(H θ-H₀ θ) ∂σ)-
          (∫ θ:S,F θ ∂σ)*(∫ θ:S,H θ-H₀ θ ∂σ))| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        (abs_sub_le (D/2*(∫ θ:S,inner ℝ (G θ) (J θ-J₀ θ) ∂σ)) (0:ℝ)
          (D^2*((∫ θ:S,F θ*(H θ-H₀ θ) ∂σ)-
            (∫ θ:S,F θ ∂σ)*(∫ θ:S,H θ-H₀ θ ∂σ))))
    _ ≤ D/2*(M*δG)+D^2*(B*δF+B*δF) := by
      rw [abs_mul,abs_div,abs_of_nonneg hD,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_mul,abs_of_nonneg (sq_nonneg D)]
      apply add_le_add (mul_le_mul_of_nonneg_left hGrad (div_nonneg hD (by norm_num)))
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
      apply (show |(∫ θ:S,F θ*(H θ-H₀ θ) ∂σ)-(∫ θ:S,F θ ∂σ)*(∫ θ:S,H θ-H₀ θ ∂σ)| ≤
          |∫ θ:S,F θ*(H θ-H₀ θ) ∂σ|+|(∫ θ:S,F θ ∂σ)*(∫ θ:S,H θ-H₀ θ ∂σ)| by
        simpa only [sub_zero,zero_sub,abs_neg] using
          (abs_sub_le (∫ θ:S,F θ*(H θ-H₀ θ) ∂σ) (0:ℝ)
            ((∫ θ:S,F θ ∂σ)*(∫ θ:S,H θ-H₀ θ ∂σ)))).trans
      rw [abs_mul]
      exact add_le_add hCov (mul_le_mul hMeanF hMeanHd (abs_nonneg _) hB)
    _ = _ := by ring

end TuranConvex
