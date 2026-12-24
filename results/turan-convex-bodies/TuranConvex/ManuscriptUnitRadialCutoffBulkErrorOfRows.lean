module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set MeasureTheory
namespace TuranConvex

/-- Generic bulk error with the actual cutoff rows as explicit
hypotheses. In the original inner radial cutoff theorem these
hypotheses are established by the literal real smooth transition. -/
public theorem manuscript_unit_radial_cutoff_bulk_error_of_rows
    (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ → ℝ) (hCc : Continuous C)
    (ε M : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (_hM : 0 ≤ M)
    (hCL : ∀ r : ℝ, r ≤ 1-ε → C r=1)
    (hC01 : ∀ r : ℝ, 0 ≤ C r ∧ C r ≤ 1)
    (hBound : ∀ r ∈ Ioc (0:ℝ) 1, ‖f r‖ ≤ M) :
    ‖(∫ r in Ioc (0:ℝ) 1, C r • f r) -
      (∫ r in Ioc (0:ℝ) 1, f r)‖ ≤ M*ε := by
  let I := Ioc (0:ℝ) 1
  let J := Ioc (1-ε) 1
  let G := fun r : ℝ => C r • f r-f r
  have hsub : J ⊆ I := fun r hr => ⟨(sub_nonneg.mpr hε₁).trans_lt hr.1,hr.2⟩
  have hGs : Continuous G := (hCc.smul hf).sub hf
  have hI : IntegrableOn f I := hf.continuousOn.integrableOn_compact isCompact_Icc
    |>.mono_set Ioc_subset_Icc_self
  have hCI : IntegrableOn (fun r : ℝ => C r • f r) I :=
    (hCc.smul hf).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hGI : IntegrableOn G I := hCI.sub hI
  have hGJ : IntegrableOn G J := hGI.mono_set hsub
  have hRest : (∫ r in I, G r) = ∫ r in J, G r := by
    have hJ : MeasurableSet J := measurableSet_Ioc
    have hR : ((volume : Measure ℝ).restrict I).restrict J = volume.restrict J := by
      rw [Measure.restrict_restrict hJ,inter_eq_left.mpr hsub]
    rw [← hR,← integral_indicator hJ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet I)] with r hr
    by_cases hrJ : r ∈ J
    · rw [indicator_of_mem hrJ]
    · have hrL : r ≤ 1-ε := le_of_not_gt (fun hgt => hrJ ⟨hgt,hr.2⟩)
      rw [indicator_of_notMem hrJ]
      change C r • f r-f r=0
      rw [hCL r hrL,one_smul,sub_self]
  have hGbound : ∀ᵐ r ∂(volume : Measure ℝ).restrict J, ‖G r‖ ≤ M := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet J)] with r hr
    change ‖C r • f r-f r‖ ≤ M
    have hScale : (C r-1) • f r = C r • f r-f r := by
      rw [sub_smul,one_smul]
    rw [← hScale,norm_smul,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (hC01 r).2)]
    have ha : -(C r-1) ≤ 1 := by linarith only [(hC01 r).1]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      (by simpa only [one_mul] using hBound r (hsub hr))
  have hMass : (volume : Measure ℝ).real J = ε := by
    change (volume (Ioc (1-ε) 1)).toReal = ε
    rw [Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith only [hε])]
    ring
  have hE : (∫ r in I, C r • f r)-(∫ r in I, f r) = ∫ r in I, G r :=
    (integral_sub hCI hI).symm
  rw [hE,hRest]
  calc
    _ ≤ ∫ r in J, ‖G r‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in J, M := integral_mono_ae hGJ.norm (integrable_const _) hGbound
    _ = _ := by
      rw [integral_const,measureReal_restrict_apply_univ,hMass,smul_eq_mul,mul_comm]

end TuranConvex
