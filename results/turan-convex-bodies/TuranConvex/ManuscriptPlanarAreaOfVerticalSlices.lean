module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

open MeasureTheory Set

namespace TuranConvex

/-- Literal two-dimensional Lebesgue area of a body described by all
its vertical slices. Both functions are the continuous clamped graph
values of the actual boundary arcs in the subsequent support theorem. -/
public theorem manuscript_planar_area_of_vertical_slices
    (K : Set (ℝ×ℝ)) (a b : ℝ) (hab : a≤b) (L U : ℝ → ℝ)
    (hL : Continuous L) (hU : Continuous U)
    (hBounds : ∀ x∈Icc a b, L x≤U x)
    (hSlice : ∀ x y : ℝ, (x,y)∈K ↔ x∈Icc a b ∧ L x≤y ∧ y≤U x) :
    (volume : Measure (ℝ×ℝ)).real K = ∫ x in a..b, U x-L x := by
  let I := Icc a b
  have hI : MeasurableSet I := measurableSet_Icc
  have hMeas : MeasurableSet K := by
    have hSet : K={z : ℝ×ℝ | z.1∈I ∧ L z.1≤z.2 ∧ z.2≤U z.1} := by
      ext z
      exact hSlice z.1 z.2
    rw [hSet]
    exact (hI.preimage continuous_fst.measurable).inter
      ((isClosed_le (hL.comp continuous_fst) continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd (hU.comp continuous_fst)).measurableSet)
  have hRow (x : ℝ) :
      (volume : Measure ℝ) (Prod.mk x ⁻¹' K) =
        I.indicator (fun x => ENNReal.ofReal (U x-L x)) x := by
    by_cases hx : x∈I
    · have hSet : Prod.mk x ⁻¹' K=Icc (L x) (U x) := by
        ext y
        exact (hSlice x y).trans (and_iff_right hx)
      rw [hSet,Real.volume_Icc,indicator_of_mem hx]
    · have hSet : Prod.mk x ⁻¹' K=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hx ((hSlice x y).mp hy).1
      rw [hSet,measure_empty,indicator_of_notMem hx]
  have hNon : 0≤ᵐ[(volume : Measure ℝ).restrict I] (fun x : ℝ => U x-L x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := I) hI] with x hx
    exact sub_nonneg.mpr (hBounds x hx)
  have hM : AEStronglyMeasurable (fun x : ℝ => U x-L x) ((volume : Measure ℝ).restrict I) :=
    (hU.sub hL).aestronglyMeasurable
  rw [measureReal_def]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ) K).toReal = _
  rw [Measure.prod_apply hMeas]
  simp_rw [hRow]
  rw [lintegral_indicator hI,← integral_eq_lintegral_of_nonneg_ae hNon hM,
    intervalIntegral.integral_of_le hab,restrict_Ioc_eq_restrict_Icc]

end TuranConvex
