module

public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.Determinant
import TuranConvex.ManuscriptStarChartAddHaarIntegralPublic
import TuranConvex.ManuscriptActualUnitBallPositiveRadialIntegral

open Set Metric MeasureTheory
namespace TuranConvex

/-- Signed physical star polar change of variables through one same-body
chart. Only the actual radial pullback of the test function must be
jointly continuous. This also applies to the literal directional
cutoff derivative whose physical formulation need not be rewritten
as a globally smooth function. -/
public theorem manuscript_actual_signed_star_polar_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] [NullSingletonClass μ]
    (K : Set E) (X : E → E) (DX : E → E →L[ℝ] E) :
    let S := sphere (0:E) 1
    let T := manuscriptStarHomogeneousMap X
    let A := fun x : E => manuscriptStarHomogeneousDifferential X x (DX (‖x‖⁻¹ • x))
    Function.Injective T → T '' closedBall (0:E) 1=K →
    (∀ x : E, x ≠ 0 → HasFDerivAt T (A x) x) →
    Continuous (fun w : S => A w.val) → (∀ w : S, 0≤(A w.val).det) →
    ∀ (f : E → ℂ) (g : S × ℝ → ℂ), Continuous g →
      (∀ w : S, ∀ r : ℝ, 0<r → f (r • X w.val)=g (w,r)) →
      (∫ x in K, f x ∂μ) =
        ∫ w : S, (∫ r in Ioc (0:ℝ) 1,
          (r^(Module.finrank ℝ E-1)*(A w.val).det) • g (w,r)) ∂μ.toSphere := by
  intro S T A hIn hImage hD hCont hPos f g hg hPull
  have h0 : T 0=0 := by rw [show T = manuscriptStarHomogeneousMap X from rfl,
    manuscript_star_homogeneous_map_apply,norm_zero,zero_smul]
  let F := fun x : E => |(A x).det| • f (T x)
  let G := fun z : S × ℝ => (A z.1.val).det • g z
  have hG : Continuous G :=
    (ContinuousLinearMap.continuous_det.comp (hCont.comp continuous_fst)).smul hg
  have hRay (w : S) (r : ℝ) (hr : 0<r) : F (r • w.val)=G (w,r) := by
    have hw : ‖w.val‖=1 := mem_sphere_zero_iff_norm.mp w.property
    have hN : ‖r • w.val‖=r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hw,mul_one]
    have hU : ‖r • w.val‖⁻¹ • (r • w.val)=w.val := by
      rw [hN,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    have hu : ‖w.val‖⁻¹ • w.val=w.val := by rw [hw,inv_one,one_smul]
    have hA : A (r • w.val)=A w.val := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [A,manuscript_star_homogeneous_differential_apply,hU,hu]
    have hT : T (r • w.val)=r • X w.val := by
      change manuscriptStarHomogeneousMap X (r • w.val)=_
      rw [manuscript_star_homogeneous_map_apply,hU,hN]
    change |(A (r • w.val)).det| • f (T (r • w.val))=(A w.val).det • g (w,r)
    rw [hA,abs_of_nonneg (hPos w),hT,hPull w r hr]
  have hHaar := manuscript_star_chart_addHaar_integral_public μ K T A hIn h0 hImage hD f
  have hP := (manuscript_actual_unit_ball_positive_radial_integral μ F G hG hRay).2
  rw [hHaar,hP]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun w => ?_)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun r => smul_smul _ _ _)

end TuranConvex
