module
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Filter FormalMultilinearSeries
open scoped ENNReal BigOperators InnerProductSpace

namespace TuranConvex

private noncomputable def manuscriptAmbientPhase {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  (innerSL ℝ x).smulRight (-Complex.I)

private theorem manuscriptAmbientPhase_continuous {d : ℕ} :
    Continuous (manuscriptAmbientPhase (d := d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (-Complex.I)
  have hE : (manuscriptAmbientPhase (d := d)) =
      fun x : E => ContinuousLinearMap.compL ℝ E ℝ ℂ c (innerSL ℝ x) := by
    funext x
    apply ContinuousLinearMap.ext
    intro y
    simp only [manuscriptAmbientPhase, ContinuousLinearMap.compL_apply, c,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
  rw [hE]
  exact (ContinuousLinearMap.compL ℝ E ℝ ℂ c).continuous.comp (innerSL ℝ).continuous

private theorem manuscriptAmbientPhase_norm {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : ‖manuscriptAmbientPhase x‖ = ‖x‖ := by
  rw [manuscriptAmbientPhase, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm, norm_neg, Complex.norm_I, mul_one]

private noncomputable def manuscriptAmbientPhaseTensor {d : ℕ} (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compContinuousLinearMap
    (fun _ => manuscriptAmbientPhase x)

private theorem manuscriptAmbientPhaseTensor_continuous {d n : ℕ} :
    Continuous (manuscriptAmbientPhaseTensor (d := d) n) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A := ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin n => E →L[ℝ] ℂ)
      (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ) :=
    ContinuousMultilinearMap.compContinuousLinearMapLRight A
  change Continuous (fun x : E => L (fun _ => manuscriptAmbientPhase x))
  exact L.cont.comp (continuous_pi fun _ => manuscriptAmbientPhase_continuous)

private theorem manuscriptAmbientPhaseTensor_norm_le {d : ℕ} (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖manuscriptAmbientPhaseTensor n x‖ ≤ ‖x‖^n := by
  simpa only [manuscriptAmbientPhaseTensor, ContinuousMultilinearMap.norm_mkPiAlgebra,
    manuscriptAmbientPhase_norm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_mul] using
      (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).norm_compContinuousLinearMap_le
        (fun _ : Fin n => manuscriptAmbientPhase x)

private noncomputable def manuscriptAmbientMomentIntegrand {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) ℂ :=
  ((n.factorial : ℝ)⁻¹) • (f x • manuscriptAmbientPhaseTensor n x)

/-- Literal ambient multilinear Fourier moments at zero, with the physical
phase −i⟪x,ξ⟫ and the ordinary Taylor factorial. -/
public noncomputable def manuscriptAmbientFourierMoments {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) ℂ :=
  fun n => ∫ x, manuscriptAmbientMomentIntegrand f n x

private theorem manuscriptAmbientMomentIntegrand_bound {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (B : ℝ)
    (hS : ∀ x, f x ≠ 0 → ‖x‖ ≤ B) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖manuscriptAmbientMomentIntegrand f n x‖ ≤ ‖f x‖ * (B^n/(n.factorial:ℝ)) := by
  by_cases hx : f x = 0
  · have hz : (0 : ℂ) • manuscriptAmbientPhaseTensor n x = 0 := by
      ext m
      simp only [_root_.smul_apply, _root_.zero_apply, smul_eq_mul, zero_mul]
    have hzr : ((n.factorial : ℝ)⁻¹) •
        (0 : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) ℂ) = 0 := by
      ext m
      simp only [_root_.smul_apply, _root_.zero_apply, smul_zero]
    calc
      ‖manuscriptAmbientMomentIntegrand f n x‖ = 0 := by
        rw [manuscriptAmbientMomentIntegrand, hx, hz, hzr, norm_zero]
      _ ≤ ‖f x‖ * (B^n/(n.factorial:ℝ)) := by rw [hx, norm_zero, zero_mul]
  · have hpos : 0 ≤ ((n.factorial : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hT : ‖manuscriptAmbientPhaseTensor n x‖ ≤ B^n :=
      (manuscriptAmbientPhaseTensor_norm_le n x).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hS x hx) n)
    calc
      _ ≤ ((n.factorial : ℝ)⁻¹) * (‖f x‖ * ‖manuscriptAmbientPhaseTensor n x‖) := by
        unfold manuscriptAmbientMomentIntegrand
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left
          ((manuscriptAmbientPhaseTensor n x).opNorm_smul_le (f x)) hpos
      _ ≤ ((n.factorial : ℝ)⁻¹) * (‖f x‖ * B^n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (norm_nonneg _)) hpos
      _ = _ := by rw [div_eq_mul_inv, mul_comm ((n.factorial : ℝ)⁻¹), mul_assoc]

private theorem manuscriptAmbientMomentIntegrand_integrable {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f)
    (B : ℝ) (hS : ∀ x, f x ≠ 0 → ‖x‖ ≤ B) (n : ℕ) :
    Integrable (manuscriptAmbientMomentIntegrand f n) := by
  have hm : AEStronglyMeasurable (manuscriptAmbientMomentIntegrand f n) volume := by
    unfold manuscriptAmbientMomentIntegrand
    have hT : AEStronglyMeasurable (manuscriptAmbientPhaseTensor (d := d) n) volume :=
      (manuscriptAmbientPhaseTensor_continuous (d := d) (n := n)).aestronglyMeasurable
    exact (hf.aestronglyMeasurable.smul hT).const_smul ((n.factorial : ℝ)⁻¹)
  exact (hf.norm.mul_const _).mono' hm
    (ae_of_all volume (manuscriptAmbientMomentIntegrand_bound f B hS n))

/-- Actual ambient compact support supplies the factorial coefficient bound
for the literal real-frequency multilinear series, not an assumed family. -/
public theorem manuscript_ambient_fourier_moments_bound_and_radius_top {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f)
    (B : ℝ) (hS : ∀ x, f x ≠ 0 → ‖x‖ ≤ B) :
    let p := manuscriptAmbientFourierMoments f
    (∀ n, ‖p n‖ ≤ (∫ x, ‖f x‖) * (B^n/(n.factorial:ℝ))) ∧ p.radius = ⊤ := by
  let p := manuscriptAmbientFourierMoments f
  let A := ∫ x, ‖f x‖
  have hp (n : ℕ) : ‖p n‖ ≤ A * (B^n/(n.factorial:ℝ)) := by
    change ‖∫ x, manuscriptAmbientMomentIntegrand f n x‖ ≤ _
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hf.norm.mul_const _)
      (ae_of_all volume (manuscriptAmbientMomentIntegrand_bound f B hS n))
  refine ⟨hp, (radius_eq_top_iff_summable_norm p).2 ?_⟩
  intro r
  have hs : Summable (fun n : ℕ => A * ((B*(r:ℝ))^n/(n.factorial:ℝ))) :=
    (Real.summable_pow_div_factorial (B*(r:ℝ))).mul_left A
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)) (fun n => ?_) hs
  calc
    _ ≤ (A*(B^n/(n.factorial:ℝ)))*(r:ℝ)^n :=
      mul_le_mul_of_nonneg_right (hp n) (pow_nonneg r.coe_nonneg _)
    _ = _ := by rw [mul_pow, mul_assoc, div_mul_eq_mul_div]

/-- Evaluate the verified actual ambient moment series on the same
frequency in every coordinate. -/
public theorem manuscript_ambient_fourier_moment_diagonal {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f)
    (B : ℝ) (hS : ∀ x, f x ≠ 0 → ‖x‖ ≤ B)
    (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    manuscriptAmbientFourierMoments f n (fun _ => ξ) =
      ∫ x, f x * (((↑(-inner ℝ x ξ) : ℂ) * Complex.I)^n/(n.factorial:ℂ)) := by
  change (∫ x, manuscriptAmbientMomentIntegrand f n x) (fun _ : Fin n => ξ) = _
  rw [ContinuousMultilinearMap.integral_apply
    (manuscriptAmbientMomentIntegrand_integrable f hf B hS n)]
  apply integral_congr_ae
  exact ae_of_all volume (fun x => by
    simp only [manuscriptAmbientMomentIntegrand, manuscriptAmbientPhaseTensor,
      _root_.smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, manuscriptAmbientPhase,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_inv,
      Complex.ofReal_natCast, smul_eq_mul, neg_mul, mul_neg, div_eq_mul_inv]
    ac_rfl)

end TuranConvex
