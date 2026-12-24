module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TuranConvex

public theorem manuscript_compact_transverse_integral_continuous
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) (S : Set Y) (hS : MeasurableSet S) (hSfin : μ S ≠ ∞)
    (G : ℝ × Y → ℂ) (hG : Continuous G)
    (M : ℝ) (hM : ∀ r y, ‖G (r,y)‖ ≤ M)
    (hzero : ∀ r y, y ∉ S → G (r,y) = 0) :
    Continuous (fun r : ℝ => ∫ y, G (r,y) ∂μ) := by
  rw [continuous_iff_seqContinuous]
  intro u r hu
  let B := S.indicator (fun _ : Y => M)
  have hB : Integrable B μ := (integrable_indicator_iff hS).2 (integrableOn_const hSfin)
  have hm (s : ℝ) : AEStronglyMeasurable (fun y : Y => G (s,y)) μ :=
    (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound (s : ℝ) : ∀ᵐ y ∂μ, ‖G (s,y)‖ ≤ B y :=
    ae_of_all _ (fun y => by
      by_cases hy : y ∈ S
      · change ‖G (s,y)‖ ≤ S.indicator (fun _ : Y => M) y
        rw [indicator_of_mem hy]
        exact hM s y
      · rw [show B y = 0 from indicator_of_notMem hy _, hzero s y hy, norm_zero])
  exact tendsto_integral_of_dominated_convergence
    (F := fun n y => G (u n,y)) (f := fun y => G (r,y)) B
    (fun n => hm (u n)) hB (fun n => hbound (u n))
    (ae_of_all _ (fun y => ((hG.comp (continuous_id.prodMk continuous_const)).tendsto r).comp hu))

end TuranConvex
