module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.Calculus.Deriv.Add

public section
open Set Metric Filter Asymptotics
open scoped Topology

namespace TuranConvex

/-- Uniform scalar mean value argument making the physical rotation orbit
differentiable in the continuous-function sup norm. -/
theorem compareShapeVariation_uniformOrbitDerivative_of_scalar
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (F G : ℝ → C(T,ℝ)) (hG : ContinuousAt G 0)
    (hScalar : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t) :
    HasDerivAt F (G 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hG ε hε
  have hδ2 : 0 < δ/2 := half_pos hδ
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ2] with t ht
  have htabs : |t| < δ/2 := by simpa only [mem_ball,Real.dist_eq,sub_zero] using ht
  have htJ : t ∈ Icc (-(δ/2)) (δ/2) := abs_le.mp htabs.le
  have h0J : (0:ℝ) ∈ Icc (-(δ/2)) (δ/2) := ⟨neg_nonpos.mpr hδ2.le,hδ2.le⟩
  rw [zero_add]
  apply (ContinuousMap.norm_le (F t - F 0 - t • G 0) (mul_nonneg hε.le (norm_nonneg t))).2
  intro x
  let φ : ℝ → ℝ := fun s => F s x - s * G 0 x
  let D : ℝ → ℝ := fun s => G s x - G 0 x
  have hφ (s : ℝ) (_ : s ∈ Icc (-(δ/2)) (δ/2)) :
      HasDerivWithinAt φ (D s) (Icc (-(δ/2)) (δ/2)) s := by
    have hs : HasDerivAt φ (D s) s :=
      HasDerivAt.fun_sub (hScalar s x) (hasDerivAt_mul_const (x := s) (G 0 x))
    exact hs.hasDerivWithinAt
  have hD (s : ℝ) (hs : s ∈ Icc (-(δ/2)) (δ/2)) : ‖D s‖ ≤ ε := by
    have hsabs : |s| ≤ δ/2 := abs_le.mpr hs
    have hsd : dist s 0 < δ := by
      rw [Real.dist_eq,sub_zero]
      exact hsabs.trans_lt (half_lt_self hδ)
    have hGdist := hclose hsd
    rw [dist_eq_norm] at hGdist
    have heval := ContinuousMap.norm_coe_le_norm (G s - G 0) x
    exact heval.trans hGdist.le
  have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ hD (convex_Icc _ _) h0J htJ
  change ‖F t x - F 0 x - t*G 0 x‖ ≤ ε*‖t‖
  change ‖(F t x-t*G 0 x) - (F 0 x-0*G 0 x)‖ ≤ ε*‖t-0‖ at hM
  rw [zero_mul,sub_zero,sub_zero] at hM
  simpa only [sub_right_comm] using hM

/-- Jointly continuous true pointwise derivative of a jointly continuous
scalar field gives the derivative in the compact continuous-function norm. -/
theorem compareShapeVariation_compactCurry_derivativeOfScalar
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (F H : C(ℝ × T, ℝ))
    (hScalar : ∀ t x, HasDerivAt (fun s => F (s,x)) (H (t,x)) t) :
    HasDerivAt (fun t => F.curry t) (H.curry 0) 0 := by
  have hH : Continuous (fun t => H.curry t) := H.curry.continuous
  apply compareShapeVariation_uniformOrbitDerivative_of_scalar
    (fun t => F.curry t) (fun t => H.curry t) hH.continuousAt
  intro t x
  exact hScalar t x

end TuranConvex
