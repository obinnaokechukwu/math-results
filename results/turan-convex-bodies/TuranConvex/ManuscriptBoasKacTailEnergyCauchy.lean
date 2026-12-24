module
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_boaskac_bounded_monotone_energy_controls_cauchy
    {E : Type*} [NormedAddCommGroup E] (p : ℕ → E) (e : ℕ → ℝ)
    (hMono : Monotone e) (hBound : BddAbove (Set.range e))
    (hDiff : ∀ i j : ℕ, i ≤ j → ‖p i - p j‖ ^ 2 ≤ 2 * (e j - e i)) :
    CauchySeq p := by
  let L : ℝ := ⨆ n, e n
  have hL (n : ℕ) : e n ≤ L := le_ciSup hBound n
  have hT : Tendsto e atTop (𝓝 L) := tendsto_atTop_ciSup hMono hBound
  let b (n : ℕ) : ℝ := Real.sqrt (2*(L-e n))
  rw [cauchySeq_iff_le_tendsto_0]
  refine ⟨b, fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · intro m n N hm hn
    have hb : 0 ≤ 2 * (L-e N) := mul_nonneg zero_le_two (sub_nonneg.mpr (hL N))
    have cap (i j : ℕ) (hNi : N ≤ i) (hij : i ≤ j) :
        ‖p i - p j‖ ≤ b N := by
      apply (Real.le_sqrt (norm_nonneg _) hb).2
      exact (hDiff i j hij).trans (by linarith only [hL j,hMono hNi])
    rcases le_total m n with h | h
    · rw [dist_eq_norm]
      exact cap m n hm h
    · rw [dist_eq_norm, norm_sub_rev]
      exact cap n m hn h
  · have hConst : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
    have hD : Tendsto (fun n => L - e n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using hConst.sub hT
    have hTwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have hS : Tendsto (fun n => 2 * (L-e n)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hTwo.mul hD
    have H := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hS
    change Tendsto (fun n => Real.sqrt (2 * (L-e n))) atTop (𝓝 (Real.sqrt 0)) at H
    rw [Real.sqrt_zero] at H
    exact H

end TuranConvex
