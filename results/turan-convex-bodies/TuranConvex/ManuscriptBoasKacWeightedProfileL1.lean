module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Algebra.Order.GroupWithZero.Basic
import Turan.Standalone.PoissonRealNegation

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_weighted_even_line_integrable
    (n : ℕ) (W : ℝ → ℝ) (hWc : Continuous W) (hW : ∀ t, 0 ≤ W t)
    (hWEven : Function.Even W)
    (hWeight : IntegrableOn (fun t : ℝ => t^n * W t) (Ioi 0)) :
    Integrable W := by
  have hTail : IntegrableOn W (Ioi 1) := by
    have hWeight' : IntegrableOn (fun t : ℝ => t^n * W t) (Ioi 1) :=
      hWeight.mono_set (fun t ht => lt_trans zero_lt_one ht)
    have hMaj : Integrable (fun t : ℝ => t^n * W t)
        ((volume : Measure ℝ).restrict (Ioi 1)) := hWeight'
    refine hMaj.mono' hWc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    change 1 < t at ht
    rw [Real.norm_of_nonneg (hW t)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (n := n) ht.le) (hW t)
  have hLocal : IntegrableOn W (Icc (0 : ℝ) 1) :=
    hWc.continuousOn.integrableOn_Icc
  have hPos : IntegrableOn W (Ioi 0) := (hLocal.union hTail).mono_set (fun t ht => by
    by_cases h : t ≤ 1
    · exact Or.inl ⟨le_of_lt ht,h⟩
    · exact Or.inr (lt_of_not_ge h))
  have hNeg : IntegrableOn (fun t : ℝ => W (-t)) (Ioi 0) := by
    rw [funext hWEven]
    exact hPos
  exact (TuranLiteralPoisson.real_integral_split_by_negation W hPos hNeg).1

end TuranConvex
