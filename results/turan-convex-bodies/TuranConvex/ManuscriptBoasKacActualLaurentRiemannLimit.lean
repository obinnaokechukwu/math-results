module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Basic
import TuranConvex.ManuscriptBoasKacOriginalTwoSidedRiemannLimit
import TuranConvex.ManuscriptBoasKacSignedSamplesLeftGrid

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace TuranConvex

public theorem manuscript_boaskac_actual_original_laurent_riemann_limit
    (φ : ℝ → ℂ) (hφC : Continuous φ) (hZ : ∀ s : ℝ, 2 ≤ |s| → φ s = 0)
    (t : ℝ) :
    Tendsto (fun n : ℕ =>
      let m := n+1
      let δ : ℝ := 2/(m : ℝ)
      let z := Complex.exp ((-(δ*t) : ℝ) * Complex.I)
      (δ : ℂ) * ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), φ (δ * (k : ℝ)) * z^k)
      atTop (𝓝 (∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I))) := by
  let F (s : ℝ) := φ s * Complex.exp ((-(s*t) : ℝ)*Complex.I)
  have hFC : Continuous F := hφC.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp ((continuous_id.mul continuous_const).neg)).mul continuous_const))
  have HI : (∫ s in (-2 : ℝ)..2, F s) = ∫ s : ℝ, F s := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      by_cases hs : s ∈ Ioc (-2 : ℝ) 2
      · rw [indicator_of_mem hs]
      · have hAbs : 2 ≤ |s| := by
          rcases not_and_or.mp (fun h => hs h) with hl | hr
          · exact (by linarith only [le_of_not_gt hl] : (2 : ℝ) ≤ -s).trans (neg_le_abs s)
          · exact (le_of_not_ge hr).trans (le_abs_self s)
        have hF : F s = 0 := by unfold F; rw [hZ s hAbs,zero_mul]
        rw [indicator_of_notMem hs,hF]
  have H := manuscript_boaskac_original_two_sided_mesh_integral_limit F hFC
  rw [HI] at H
  apply H.congr
  intro n
  have E := manuscript_boaskac_original_signed_samples_equal_left_grid φ hZ (n+1) (Nat.succ_pos n) t
  simp only [Nat.cast_succ] at E ⊢
  exact congrArg (fun y : ℂ => ((2 / (n+1 : ℝ) : ℝ) : ℂ) * y) E.symm

end TuranConvex
