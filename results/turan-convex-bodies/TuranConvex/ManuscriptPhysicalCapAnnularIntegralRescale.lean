module

public import TuranConvex.ManuscriptCapDyadicTelescope
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set MeasureTheory
namespace TuranConvex

/-- Genuine Lebesgue change of variables in one physical cap
annulus. The new integral is over the real line, but its annular
cutoff proves the original 0<r<1 condition and no extrapolated
phase or radial data is used. -/
public theorem manuscript_physical_cap_annular_integral_rescale
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (R : ℝ) (hR : 0<R) (hR₂ : R≤2/3) :
    (∫ r in Ioo (0:ℝ) 1, manuscriptCapDyadicAnnularCutoff (r/R) • f r)=
      R • (∫ w : ℝ, manuscriptCapDyadicAnnularCutoff w • f (R*w)) := by
  let J := Ioo (0:ℝ) 1
  let g := fun r : ℝ => manuscriptCapDyadicAnnularCutoff (r/R) • f r
  have hAnn := manuscript_cap_dyadic_cutoff_data.2.2.2.2.2
  have hSupport (r : ℝ) (hr : r∉J) : g r=0 := by
    have hFar : r/R∉Icc (1/2:ℝ) (9/8) := by
      intro h
      have h₁ : (1/2:ℝ)*R≤r := (le_div_iff₀ hR).1 h.1
      have h₂ : r≤(9/8:ℝ)*R := (div_le_iff₀ hR).1 h.2
      have h₃ : (9/8:ℝ)*R≤3/4 := by linarith only [hR₂]
      exact hr ⟨(mul_pos (by norm_num) hR).trans_le h₁,
        (h₂.trans h₃).trans_lt (by norm_num)⟩
    have hz : manuscriptCapDyadicAnnularCutoff (r/R)=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hFar (hAnn h))
    change manuscriptCapDyadicAnnularCutoff (r/R) • f r=0
    rw [hz,zero_smul]
  have hG : J.indicator g=g := by
    funext r
    by_cases hr : r∈J
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr,hSupport r hr]
  have hMap : ENNReal.ofReal |R| • Measure.map (R*·) volume=volume :=
    Real.smul_map_volume_mul_left hR.ne'
  have hEmbed : MeasurableEmbedding (fun w : ℝ => R*w) :=
    (Homeomorph.mulLeft₀ R hR.ne').isClosedEmbedding.measurableEmbedding
  change (∫ r in J, g r)=_
  rw [← integral_indicator measurableSet_Ioo,hG]
  calc
    _ = ∫ r, g r ∂(ENNReal.ofReal |R| • Measure.map (R*·) volume) :=
      congrArg (fun μ : Measure ℝ => ∫ r, g r ∂μ) hMap.symm
    _ = R • (∫ w : ℝ, g (R*w)) := by
      rw [integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos hR,hEmbed.integral_map]
    _ = _ := by
      apply congrArg (fun e : F => R • e)
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun w => ?_)
      change manuscriptCapDyadicAnnularCutoff ((R*w)/R) • f (R*w)=_
      rw [show (R*w)/R=w by rw [mul_comm R w,mul_div_cancel_right₀ w hR.ne']]

end TuranConvex
