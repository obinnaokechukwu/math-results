module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos

open Set Metric MeasureTheory

namespace TuranConvex

/-- Positivity of the actual transverse disk moment of each shifted radial
monomial. This is true in dimension zero as well; no density or shape
constant is assumed. -/
public theorem manuscript_transverse_shifted_radial_moment_pos
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (j : ℕ) :
    let C := closedBall (0:W) 1
    let f := fun v : W => (1-‖v‖^2)^j
    IntegrableOn f C ∧ 0 < ∫ v in C, f v := by
  intro C f
  have hC : MeasurableSet C := isClosed_closedBall.measurableSet
  have hf : Continuous f := (continuous_const.sub (continuous_norm.pow 2)).pow j
  have hI : IntegrableOn f C := hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hN : 0 ≤ᵐ[(volume : Measure W).restrict C] f := by
    filter_upwards [ae_restrict_mem hC] with v hv
    have hv₀ : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have hq : ‖v‖^2 ≤ (1:ℝ)^2 := (sq_le_sq₀ (norm_nonneg v) zero_le_one).mpr hv₀
    exact pow_nonneg (sub_nonneg.mpr (hq.trans_eq (one_pow 2))) _
  refine ⟨hI,(setIntegral_pos_iff_support_of_nonneg_ae hN hI).mpr ?_⟩
  have hSub : ball (0:W) 1 ⊆ Function.support f ∩ C := by
    intro v hv
    have hv₀ : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
    have hq : ‖v‖^2 < (1:ℝ)^2 := (sq_lt_sq₀ (norm_nonneg v) zero_le_one).mpr hv₀
    have hp : 0 < f v := pow_pos (sub_pos.mpr (hq.trans_eq (one_pow 2))) _
    exact ⟨hp.ne',ball_subset_closedBall hv⟩
  exact (measure_ball_pos (volume : Measure W) (0:W) zero_lt_one).trans_le (measure_mono hSub)

end TuranConvex
