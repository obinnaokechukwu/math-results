module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped Pointwise ENNReal

namespace TuranConvex

public theorem manuscript_actual_competitive_supported_volume_bounds
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hKB : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ K)
    (hKt : K ⊆ closedBall 0 2)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hf : Integrable f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K)
    (hOne : ∀ x, f x ≤ 1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let M := (2 : ℝ)^(d+1)
    b/M ≤ μ.real K ∧ (∫ x, f x ∂μ) ≤ M^2*b := by
  intro E μ b M
  have hDim : Module.finrank ℝ E = d+1 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1)
  have hlo := measureReal_mono (μ := μ) hKB (hK.measure_lt_top (μ := μ)).ne
  rw [μ.addHaar_real_closedBall' _ (by norm_num : 0 ≤ (1/2 : ℝ)),hDim] at hlo
  have hlo' : b/M ≤ μ.real K := by
    change b/(2:ℝ)^(d+1) ≤ μ.real K
    calc
      b / (2:ℝ)^(d+1) = (1/(2:ℝ))^(d+1)*b := by
        rw [div_pow,one_pow,one_div,div_eq_inv_mul]
      _ ≤ μ.real K := hlo
  let U := closedBall (0 : E) 4
  have hCover : (2 : ℝ) • K ⊆ U := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hx
    change (2 : ℝ) • y ∈ closedBall (0 : E) 4
    rw [mem_closedBall,dist_zero_right]
    have hNy : ‖y‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hKt hy
    rw [norm_smul,Real.norm_of_nonneg zero_le_two]
    simpa only [show (2 : ℝ)*2=4 by norm_num] using mul_le_mul_of_nonneg_left hNy zero_le_two
  have hU : IsCompact U := isCompact_closedBall _ _
  have hF : U.indicator f = f := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx]
      by_contra hn
      have hfne : f x ≠ 0 := ne_comm.mp hn
      exact hx ((hSupp.trans hCover) (Function.mem_support.mpr hfne))
  have h1 : Integrable (U.indicator (fun _ : E => (1 : ℝ))) μ :=
    (integrable_indicator_iff hU.measurableSet).2 (integrableOn_const (hU.measure_lt_top (μ := μ)).ne)
  have hFe : f ≤ U.indicator (fun _ : E => (1 : ℝ)) := by
    rw [← hF]
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      exact hOne x
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
  have H := integral_mono hf h1 (fun x => hFe x)
  rw [integral_indicator hU.measurableSet,integral_const] at H
  simp only [smul_eq_mul,mul_one] at H
  change (∫ x, f x ∂μ) ≤ (μ.restrict U).real univ at H
  have hRestr : (μ.restrict U).real univ = μ.real U := by
    rw [measureReal_def,Measure.restrict_apply_univ,measureReal_def]
  rw [hRestr] at H
  have hUpper : μ.real U = M^2*b := by
    change μ.real (closedBall (0 : E) 4) = _
    rw [μ.addHaar_real_closedBall' _ (by norm_num : 0 ≤ (4 : ℝ)),hDim]
    change (4 : ℝ)^(d+1)*b = ((2 : ℝ)^(d+1))^2*b
    rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow, ← pow_two ((2 : ℝ)^(d+1))]
  exact ⟨hlo',H.trans_eq hUpper⟩

end TuranConvex
