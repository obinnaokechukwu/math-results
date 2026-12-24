module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualRadialRowIntegrableAndIntegral
import TuranConvex.ManuscriptActualEuclideanPositiveDilationIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_positive_homogeneous_radial_profile_integrable
    {d : ℕ} (h : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hC : Continuous h)
    (hPos : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1, 0 < h θ.val)
    (hHom : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin (d+1))), 0 ≤ r → h (r • x) = r*h x)
    (g : ℝ → ℝ) (gC : Continuous g)
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin (d+1)) => g ‖x‖)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (d+1)) => g (h x)) := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ : Measure E := volume
  let ν := μ.toSphere
  let ρ := Measure.volumeIoiPow d
  let S := sphere (0 : E) 1
  let B := Ioi (0 : ℝ)
  let S₀ := ({(0 : E)}ᶜ : Set E)
  let P := homeomorphUnitSphereProd E
  let J := fun p : S × B => g (p.2.val * h p.1.val)
  have hJ : Continuous J :=
    gC.comp ((continuous_subtypeVal.comp continuous_snd).mul
      (hC.comp (continuous_subtypeVal.comp continuous_fst)))
  have hDim : Module.finrank ℝ E - 1 = d := by
    rw [finrank_euclideanSpace_fin,Nat.add_sub_cancel]
  have hP : MeasurePreserving P (μ.comap (↑)) (ν.prod ρ) := by
    simpa only [P,ν,ρ,hDim] using μ.measurePreserving_homeomorphUnitSphereProd
  have hνp : 0 < ν.real univ := ENNReal.toReal_pos
    (show ν univ ≠ 0 by rw [ne_eq,Measure.measure_univ_eq_zero]; exact μ.toSphere_ne_zero)
    (measure_ne_top ν univ)
  have hScale (θ : S) (x : E) : ‖h θ.val • x‖ = ‖x‖ * h θ.val := by
    rw [norm_smul,Real.norm_of_nonneg (hPos θ).le,mul_comm]
  have hRow (θ : S) : Integrable (fun r : B => J (θ,r)) ρ := by
    apply (manuscript_actual_radial_row_integrable_and_integral
      (d := d) (fun t => g (t*h θ.val))).1.mp
    have H := (manuscript_actual_euclidean_positive_dilation_integral
      (fun x : E => g ‖x‖) (h θ.val) (hPos θ)).2 hg
    exact H.congr (ae_of_all μ (fun x => congrArg g (hScale θ x)))
  let C := ∫ r : B, ‖g r.val‖ ∂ρ
  let Q := fun θ : S => ((h θ.val)^(d+1))⁻¹*C
  have hQ (θ : S) : (∫ r : B, ‖J (θ,r)‖ ∂ρ) = Q θ := by
    apply mul_left_cancel₀ hνp.ne'
    have H₁ := (manuscript_actual_radial_row_integrable_and_integral
      (d := d) (fun t => ‖g (t*h θ.val)‖)).2
    have H₂ := (manuscript_actual_radial_row_integrable_and_integral
      (d := d) (fun t => ‖g t‖)).2
    have HD := (manuscript_actual_euclidean_positive_dilation_integral
      (fun x : E => ‖g ‖x‖‖) (h θ.val) (hPos θ)).1
    change (∫ x : E, ‖g ‖h θ.val • x‖‖ ∂μ) =
      ((h θ.val)^(d+1))⁻¹ * ∫ x : E, ‖g ‖x‖‖ ∂μ at HD
    simp_rw [hScale θ] at HD
    change (∫ x : E, ‖g (‖x‖ * h θ.val)‖ ∂μ) =
      ν.real univ * ∫ r : B, ‖J (θ,r)‖ ∂ρ at H₁
    change (∫ x : E, ‖g ‖x‖‖ ∂μ) = ν.real univ * C at H₂
    rw [H₁,H₂] at HD
    calc
      _ = ((h θ.val)^(d+1))⁻¹ * (ν.real univ*C) := HD
      _ = _ := by dsimp [Q]; ac_rfl
  have hQC : Continuous Q :=
    (((hC.comp continuous_subtypeVal).pow (d+1)).inv₀
      (fun θ => pow_ne_zero _ (hPos θ).ne')).mul continuous_const
  have hQSupp : HasCompactSupport Q :=
    isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
  have hQI : Integrable Q ν := hQC.integrable_of_hasCompactSupport hQSupp
  have hJI : Integrable J (ν.prod ρ) :=
    (integrable_prod_iff hJ.aestronglyMeasurable).2
      ⟨ae_of_all ν hRow, hQI.congr (ae_of_all ν (fun θ => (hQ θ).symm))⟩
  have hComp : J ∘ P = fun x : S₀ => g (h x.val) := by
    funext x
    have hV := congrArg (fun y : S₀ => y.val) (P.symm_apply_apply x)
    change ((P.symm (P x)) : E) = x.val at hV
    simp only [P,homeomorphUnitSphereProd_symm_apply_coe] at hV
    have hV' : (P x).2.val • (P x).1.val = x.val := hV
    change g ((P x).2.val*h (P x).1.val) = g (h x.val)
    rw [← hHom _ _ (P x).2.property.out.le,hV']
  have hSI : Integrable (fun x : S₀ => g (h x.val)) (μ.comap (↑)) := by
    rw [← hComp]
    exact (hP.integrable_comp_emb (Homeomorph.measurableEmbedding _) (g := J)).2 hJI
  have hMeas : MeasurableSet S₀ := (measurableSet_singleton _).compl
  have hI : IntegrableOn (fun x : E => g (h x)) S₀ μ :=
    (integrableOn_iff_comap_subtypeVal hMeas).2 hSI
  rwa [IntegrableOn,show S₀ = ({(0 : E)}ᶜ : Set E) from rfl,restrict_compl_singleton] at hI

end TuranConvex
