module
public import TuranConvex.LiteralFourierCrossParseval
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open MeasureTheory Set Metric
open scoped ComplexConjugate

namespace TuranConvex

@[expose] public noncomputable def manuscriptThetaDensity
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) → ℂ :=
  K.indicator (fun _ => Complex.ofReal ((volume.real K)⁻¹))

public theorem manuscript_literal_ambient_cancellation
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hhalf : closedBall (0 : EuclideanSpace ℝ (Fin d)) (1/2 : ℝ) ⊆ K)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (hV : Continuous V)
    (hS : tsupport V ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (1/2 : ℝ))
    (hzero : (∫ x, V x) = 0) :
    let Θ := compareShapeVariation_manuscriptLiteralFourier (manuscriptThetaDensity K)
    let Vhat := compareShapeVariation_manuscriptLiteralFourier (fun x => Complex.ofReal (V x))
    Integrable (fun ξ => Θ ξ * conj (Vhat ξ)) ∧
      (∫ ξ, Θ ξ * conj (Vhat ξ)) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let P := manuscriptThetaDensity K
  let c := (volume.real K)⁻¹
  let U (x : E) := Complex.ofReal (V x)
  have hP (p : ENNReal) : MemLp P p volume :=
    memLp_indicator_const p hK.measurableSet.nullMeasurableSet (Complex.ofReal c)
      (Or.inr hK.measure_lt_top.ne)
  have hUc : Continuous U := Complex.continuous_ofReal.comp hV
  have hUs : tsupport U ⊆ closedBall (0 : E) (1/2 : ℝ) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hv : V x ≠ 0 := by
      intro hv
      exact (Function.mem_support.mp hx) (by simp only [U, hv, Complex.ofReal_zero])
    exact hS (subset_tsupport _ (Function.mem_support.mpr hv))
  have hUcs : HasCompactSupport U :=
    (isCompact_closedBall (0 : E) (1/2 : ℝ)).of_isClosed_subset isClosed_closure hUs
  have hU (p : ENNReal) : MemLp U p volume := hUc.memLp_of_hasCompactSupport hUcs
  obtain ⟨_, hInt, hEq⟩ := literalFourier_cross_parseval P U
    (memLp_one_iff_integrable.mp (hP 1)) (memLp_one_iff_integrable.mp (hU 1))
    (hP 2) (hU 2)
  have hphys : (∫ x, P x * conj (U x)) = 0 := by
    have huv : (∫ x, U x) = 0 := by
      change (∫ x, Complex.ofReal (V x)) = 0
      rw [integral_complex_ofReal, hzero, Complex.ofReal_zero]
    calc
      _ = ∫ x, Complex.ofReal c * conj (U x) := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        change P x * conj (U x) = Complex.ofReal c * conj (U x)
        by_cases hx : x ∈ K
        · rw [show P x = Complex.ofReal c from indicator_of_mem hx _]
        · have hp : P x = 0 := indicator_of_notMem hx _
          have hu : U x = 0 := by
            by_contra hz
            exact hx (hhalf (hUs (subset_tsupport _ (Function.mem_support.mpr hz))))
          rw [hp, hu, map_zero, mul_zero, mul_zero]
      _ = 0 := by rw [integral_const_mul, integral_conj, huv, map_zero, mul_zero]
  refine ⟨hInt, ?_⟩
  rw [hphys] at hEq
  have hk : Complex.ofReal (((2 * Real.pi)^d)⁻¹) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
  exact (mul_eq_zero.mp hEq.symm).resolve_left hk

end TuranConvex
