module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualCutoffDirectionalDataFromGauge
import TuranConvex.ManuscriptActualAxisCompactDerivativeIntegralZeroFromHaarFTC
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Metric MeasureTheory
open scoped Topology
namespace TuranConvex

/-- Actual compact directional derivative has zero restricted integral and
the exact positive homogeneous ray profile, from its actual gauge data.
The original physical chart supplies all stated geometry hypotheses. -/
public theorem manuscript_actual_cutoff_flux_physical_rows_from_gauge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (K : Set E) (hKC : IsCompact K) (hKV : Convex ℝ K) (hNhd : K ∈ 𝓝 (0:E))
    (X T : E → E) (hTdef : ∀ x : E, T x=‖x‖ • X (‖x‖⁻¹ • x))
    (hTsur : Function.Surjective T) (h₀ : T 0=0)
    (hGaugeEq : ∀ x : E, gauge K (T x)=‖x‖)
    (h : E → ℝ) (hH : ∀ w : E, ‖w‖=1 → (1/2:ℝ)≤h w)
    (hgd : ∀ x : E, x ≠ 0 →
      let u := ‖x‖⁻¹ • x
      HasFDerivAt (gauge K) ((h u)⁻¹ • innerSL ℝ u) (T x))
    (θ : sphere (0:E) 1) (t ε : ℝ) (hε : 0<ε) (hε₁ : ε<1) :
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let ζ := Complex.I*Complex.ofReal (-t/h θ.val)
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    let D := fun r : ℝ => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
    let B := fun w : S => (h w.val)⁻¹*inner ℝ w.val θ.val
    let e := fun v : S × ℝ => Complex.exp
      (ζ*Complex.ofReal (v.2*inner ℝ θ.val (X v.1.val)))
    let ex := fun y : E => Complex.exp (ζ*Complex.ofReal (inner ℝ θ.val y))
    let F := fun y : E => ex y*Complex.ofReal (C (gauge K y))
    let f := fun y : E => fderiv ℝ F y θ.val
    let g := fun v : S × ℝ => e v*(ζ*Complex.ofReal (C v.2)-Complex.ofReal (D v.2*B v.1))
    (∫ y in K, f y ∂μ)=0 ∧
    (∀ (w:S) (r:ℝ), 0<r → f (r • X w.val)=g (w,r)) := by
  intro S μ ζ C D B e ex F f g
  have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
  obtain ⟨hFD,hFC,hFI,hFout,hFrow⟩ := manuscript_actual_cutoff_directional_data_from_gauge
    K hKC hKV hNhd T hTsur h₀ hGaugeEq h hH hgd θ.val hθ t ε hε hε₁
  have hZeroWhole : (∫ y : E, f y ∂μ)=0 :=
    manuscript_actual_axis_compact_derivative_integral_zero_from_HaarFTC θ.val hθ F hFD hFC hFI
  have hZero : (∫ y in K, f y ∂μ)=0 := by
    rw [← integral_indicator hKC.isClosed.measurableSet,← hZeroWhole]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by
      by_cases hy : y∈K
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy,show f y=0 from hFout y hy])
  have hR (w : S) (r : ℝ) (hr : 0<r) : f (r • X w.val)=g (w,r) := by
    have hw : ‖w.val‖=1 := mem_sphere_zero_iff_norm.mp w.property
    have hNorm : ‖r • w.val‖=r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hw,mul_one]
    have hU : ‖r • w.val‖⁻¹ • (r • w.val)=w.val := by
      rw [hNorm,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    have hT : T (r • w.val)=r • X w.val := by
      rw [hTdef,hU,hNorm]
    let u := ‖r • w.val‖⁻¹ • (r • w.val)
    have hrr : f (T (r • w.val)) = ex (T (r • w.val)) *
        (ζ*Complex.ofReal (C ‖r • w.val‖) -
          Complex.ofReal (D ‖r • w.val‖*((h u)⁻¹*inner ℝ u θ.val))) :=
      hFrow (r • w.val) (smul_ne_zero hr.ne' (ne_of_mem_sphere w.property one_ne_zero))
    have hUw : u=w.val := hU
    rw [hT,hNorm,hUw] at hrr
    rw [hrr]
    simp only [g,e,B,ex,real_inner_smul_right]
  exact ⟨hZero,hR⟩

end TuranConvex
