module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.Support
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TuranConvex.ManuscriptActualInnerSmoothRadialBoundaryLayerFromFTC
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Metric Filter
open scoped Topology
namespace TuranConvex

/-- Actual smooth cutoff differentiability (including the gauge origin),
compact support and off-body directional derivative zero. -/
public theorem manuscript_actual_cutoff_differentiable_compact_support_from_gauge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hCpt : IsCompact K) (hConv : Convex ℝ K) (hNhd : K ∈ 𝓝 (0:E))
    (T : E → E) (hTsur : Function.Surjective T) (hT₀ : T 0=0)
    (h : E → ℝ)
    (hgd : ∀ x : E, x ≠ 0 →
      let u := ‖x‖⁻¹ • x
      HasFDerivAt (gauge K) ((h u)⁻¹ • innerSL ℝ u) (T x))
    (θ : E) (t ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    let ζ := Complex.I * Complex.ofReal (-t/h θ)
    let e := fun y : E => Complex.exp (ζ*Complex.ofReal (inner ℝ θ y))
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    let F := fun y : E => e y * Complex.ofReal (C (gauge K y))
    Differentiable ℝ F ∧ HasCompactSupport F ∧
    (∀ y : E, y ∉ K → fderiv ℝ F y θ = 0) := by
  intro ζ e C F
  have hg0 : ContinuousAt (gauge K) (0:E) := continuousAt_gauge_zero hNhd
  obtain ⟨hCD,_,_,_,hLeft,hRight,_⟩ :=
    manuscript_actual_inner_smooth_radial_boundary_layer_from_FTC ε hε hε₁.le
  have hEx (y : E) : DifferentiableAt ℝ e y := by
    unfold e
    exact ((Complex.ofRealCLM.differentiableAt.comp y
      (innerSL ℝ θ).differentiableAt).const_mul ζ).cexp
  have hFD : Differentiable ℝ F := by
    intro y
    by_cases hy : y = 0
    · subst y
      have hU : ∀ᶠ z in 𝓝 (0:E), gauge K z < 1-ε := by
        have hh : Tendsto (gauge K) (𝓝 (0:E)) (𝓝 (0:ℝ)) := by
          have hzero : Tendsto (gauge K) (𝓝 (0:E)) (𝓝 (gauge K (0:E))) := hg0
          rwa [gauge_zero] at hzero
        exact hh.eventually (gt_mem_nhds (sub_pos.mpr hε₁))
      have hEq : F =ᶠ[𝓝 (0:E)] e := by
        filter_upwards [hU] with y hy
        change e y * Complex.ofReal (C (gauge K y)) = e y
        have hCy : C (gauge K y)=1 := hLeft _ hy.le
        rw [hCy,Complex.ofReal_one,mul_one]
      exact (hEx 0).congr_of_eventuallyEq hEq
    · obtain ⟨x,rfl⟩ := hTsur y
      have hx : x ≠ 0 := fun h => hy (by rwa [h])
      have hGd := (hgd x hx).differentiableAt
      have hCd : DifferentiableAt ℝ C (gauge K (T x)) :=
        (hCD _).differentiableAt
      exact (hEx _).mul (Complex.ofRealCLM.differentiableAt.comp _
        (hCd.comp _ hGd))
  have hFC : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact hCpt
    intro y hy
    by_contra hyK
    have hNG : 1 ≤ gauge K y := le_of_not_gt fun hlt =>
      hyK (interior_subset ((gauge_lt_one_iff_mem_interior hConv hNhd).mp hlt))
    have hCy : C (gauge K y)=0 := hRight _ hNG
    exact hy (show F y = 0 by
      change e y * Complex.ofReal (C (gauge K y)) = 0
      rw [hCy,Complex.ofReal_zero,mul_zero])
  have hOut (y : E) (hy : y ∉ K) : fderiv ℝ F y θ = 0 := by
    have hSupp : tsupport F ⊆ K := by
      apply closure_minimal _ hCpt.isClosed
      intro z hz
      by_contra hn
      have hg : 1 ≤ gauge K z := le_of_not_gt fun hlt =>
        hn (interior_subset ((gauge_lt_one_iff_mem_interior hConv hNhd).mp hlt))
      have hCz : C (gauge K z)=0 := hRight _ hg
      exact hz (show F z = 0 by
        change e z * Complex.ofReal (C (gauge K z)) = 0
        rw [hCz,Complex.ofReal_zero,mul_zero])
    rw [fderiv_of_notMem_tsupport ℝ (fun hm => hy (hSupp hm))]; rfl
  exact ⟨hFD,hFC,hOut⟩

end TuranConvex
