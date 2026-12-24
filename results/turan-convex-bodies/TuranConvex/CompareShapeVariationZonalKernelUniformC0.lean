module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import TuranConvex.CompareShapeVariationZonalKernelNormalizedC0Error

public section
open MeasureTheory Set Metric Filter
open scoped Topology

namespace TuranConvex

/-- The actual normalized polynomial operator converges uniformly on the
sphere once actual cap transport has identified the same mass at each center. -/
theorem compareShapeVariation_zonalKernel_uniformC0
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (σ : Measure (sphere (0:E) 1))
    [IsProbabilityMeasure σ] [Measure.IsOpenPosMeasure σ]
    (x₀ : sphere (0:E) 1)
    (hcenter : ∀ (x : sphere (0:E) 1) (r : ℝ), σ (ball x r) = σ (ball x₀ r))
    (f : C(sphere (0:E) 1,ℝ)) :
    let K (n : ℕ) (x y : sphere (0:E) 1) := ((1+inner ℝ (x:E) (y:E))/2)^n
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : sphere (0:E) 1,
      |(∫ y, K n x y*f y ∂σ)/(∫ y, K n x y ∂σ)-f x| < ε := by
  let K (n : ℕ) (x y : sphere (0:E) 1) := ((1+inner ℝ (x:E) (y:E))/2)^n
  change ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : sphere (0:E) 1,
    |(∫ y, K n x y*f y ∂σ)/(∫ y, K n x y ∂σ)-f x| < ε
  intro ε hε
  have hε2 : 0 < ε/2 := half_pos hε
  have : CompactSpace (sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  obtain ⟨r,hr,hmod⟩ := f.uniform_continuity (ε/2) hε2
  let δ : ℝ := min (r/2) (1/2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos zero_lt_one)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (half_lt_self zero_lt_one)
  have hδr : δ ≤ r := (min_le_left _ _).trans (half_le_self hr.le)
  let c := σ.real (ball x₀ (δ/2))
  let w : ℝ := (1-δ^2/4)/(1-δ^2/16)
  have hs : 0 < δ^2 := pow_pos hδ _
  have hs1 : δ^2 ≤ 1 := pow_le_one₀ hδ.le hδ1.le
  have hl : 0 < 1-δ^2/16 := by linarith only [hs1]
  have hw0 : 0 ≤ w := div_nonneg (by linarith only [hs1]) hl.le
  have hw1 : w < 1 := (div_lt_one hl).2 (by linarith only [hs])
  have ht : Tendsto (fun n : ℕ => 2*‖f‖*(w^n/c)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hw0 hw1).div_const c).const_mul (2*‖f‖)
    simpa only [zero_div,mul_zero] using h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε2))
  refine ⟨N,fun n hn x => ?_⟩
  have hm (y : sphere (0:E) 1) : |f y| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm f y)
  have hlocal (y : sphere (0:E) 1) (hy : y ∈ ball x δ) : |f y-f x| ≤ ε/2 := by
    have hy' : dist y x < r := (mem_ball.mp hy).trans_le hδr
    have hf' : dist (f y) (f x) < ε/2 := hmod hy'
    exact (by simpa only [Real.dist_eq] using hf'.le)
  have he := compareShapeVariation_zonalKernel_normalizedC0Error σ x δ hδ hδ1 n
    f f.continuous ‖f‖ (ε/2) (norm_nonneg _) hε2.le hm hlocal
  have hac : σ.real (ball x (δ/2)) = c := by
    change (σ (ball x (δ/2))).toReal = (σ (ball x₀ (δ/2))).toReal
    rw [hcenter x (δ/2)]
  have hh : |(∫ y, K n x y*f y ∂σ)/(∫ y, K n x y ∂σ)-f x| ≤
      ε/2+2*‖f‖*(w^n/c) := by
    rw [hac] at he
    exact he
  have htail : 2*‖f‖*(w^n/c) < ε/2 := hN n hn
  exact hh.trans_lt (by linarith only [htail])

end TuranConvex
