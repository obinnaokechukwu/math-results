module
import Mathlib.Topology.Algebra.Polynomial
public import TuranConvex.ManuscriptActualRadialBallPolynomialShiftedLatitudeFourier
import TuranConvex.ManuscriptAxialEvenPartShiftedPolynomial
import TuranConvex.ManuscriptLatitudeLinearPhaseEvenProjection
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.LiteralFourierManuscriptBallPolynomialSpectralDomain
import Mathlib.Topology.ClusterPt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Set Metric MeasureTheory
namespace TuranConvex

/-- Convert an even true axial transform with ball-slice weight into
one actual physical radial ball polynomial of the prescribed fixed
degree. The normal polynomial may first have both parities; only its
even part is needed, and all frequencies, including zero, are kept. -/
public theorem manuscript_actual_even_axial_transform_realized_by_ball_polynomial
    (d N : ℕ) (hd : 2≤d) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖=1)
    (P : Polynomial ℝ) (hP : P.natDegree≤2*N) (F : ℝ → ℂ) (hEven : Function.Even F)
    (hFc : Continuous F) (hF : ∀ t : ℝ, t ≠ 0 → F t = ∫ y in (-1:ℝ)..1,
       Complex.exp (Complex.I*Complex.ofReal (-(t*y))) *
          Complex.ofReal ((1-y^2)^(((d:ℝ)-1)/2)*P.eval y)) :
    ∃ q : Fin (N+1) → ℝ, ∀ t : ℝ, F t =
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity d N q) (t • v) := by
  let E := EuclideanSpace ℝ (Fin d)
  let W := LinearMap.ker ((innerSL ℝ v).toLinearMap)
  let n := Module.finrank ℝ W
  let a : ℝ := ((d:ℝ)-1)/2
  let k := fun y : ℝ => Real.sqrt (1-y^2)
  let A := fun y : ℝ => Complex.ofReal ((1-y^2)^a*P.eval y)
  obtain ⟨R,hR,hRval⟩ := manuscript_axial_even_part_shifted_polynomial P N hP
  obtain ⟨q,_,hq⟩ := manuscript_actual_radial_ball_polynomial_shifted_latitude_fourier d N R hR v hv
  have hDim := (manuscript_spherical_axis_tangent_haar v hv).1
  change n+1=Module.finrank ℝ E at hDim
  rw [finrank_euclideanSpace,Fintype.card_fin] at hDim
  have hDimR : (n:ℝ)+1=d := by exact_mod_cast hDim
  have ha0 : 0≤a := by
    dsimp [a]
    have hh : (2:ℝ)≤d := by exact_mod_cast hd
    linarith
  have hAw : Continuous A :=
    Complex.continuous_ofReal.comp
      (((Real.continuous_rpow_const ha0).comp (continuous_const.sub (continuous_id.pow 2))).mul P.continuous)
  have hK (y : ℝ) (hy : y∈Ioo (-1:ℝ) 1) : (1-y^2)^a = (k y)^n := by
    have hw : 0≤1-y^2 := by
      have hl := mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1] : 0<1+y)
      nlinarith only [hl]
    change (1-y^2)^a=(Real.sqrt (1-y^2))^n
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast ((1-y^2)^(1/2:ℝ)) n,← Real.rpow_mul hw]
    congr 1
    dsimp [a]
    linarith only [hDimR]
  let D := fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity d N q) (t • v)
  have hNZ (t : ℝ) (ht : t ≠ 0) : F t=D t := by
    let z := Complex.I*Complex.ofReal (-t)
    let e := fun y : ℝ => Complex.exp (z*(y:ℂ))
    have he : Continuous e :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hi : IntervalIntegrable (fun y => e y*A y) volume (-1) 1 :=
      (he.mul hAw).intervalIntegrable _ _
    have hj : IntervalIntegrable (fun y => e y*A (-y)) volume (-1) 1 :=
      (he.mul (hAw.comp continuous_neg)).intervalIntegrable _ _
    have hz (y : ℝ) : z*(y:ℂ)=Complex.I*Complex.ofReal (-(t*y)) := by
      simp only [z,Complex.ofReal_neg,Complex.ofReal_mul,neg_mul,mul_neg]
      ring
    have hz' (y : ℝ) : (-z)*(y:ℂ)=Complex.I*Complex.ofReal (-((-t)*y)) := by
      simp only [z,Complex.ofReal_neg,Complex.ofReal_mul,neg_mul,mul_neg,neg_neg]
      ring
    have hI : (∫ y in (-1:ℝ)..1,e y*A y)=F t := by
      rw [hF t ht]
      simp only [e,hz,A,a]
    have hJ : (∫ y in (-1:ℝ)..1, Complex.exp ((-z)*(y:ℂ))*A y)=F (-t) := by
      rw [hF (-t) (neg_ne_zero.mpr ht)]
      simp only [hz',A,a]
    have hE := manuscript_latitude_linear_phase_even_projection z A hi hj
    rw [hI,hJ,hEven t] at hE
    have hEq : (F t+F t)/2=F t := by ring
    rw [hEq] at hE
    rw [← hE,show D t=compareShapeVariation_manuscriptLiteralFourier
      (manuscriptBallPolynomialDensity d N q) (t • v) from rfl,hq t,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
      integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
    have hyS : (-y)^2=y^2 := neg_sq _
    have hg : (A y+A (-y))/2 =
        Complex.ofReal ((k y)^n*R.eval (1-y^2)) := by
      simp only [A,hyS,hRval,hK y hy,Complex.ofReal_mul,Complex.ofReal_div,
        Complex.ofReal_add,Complex.ofReal_ofNat]
      ring
    change Complex.exp (z*(y:ℂ))*((A y+A (-y))/2) =
      Complex.ofReal ((k y)^n*R.eval (1-y^2))*Complex.exp (Complex.I*Complex.ofReal (-(t*y)))
    rw [hz,hg,mul_comm]
  have hD : Continuous D :=
    (compareShapeVariation_literalFourier_continuous_bounded _
      (manuscript_ballPolynomial_spectral_domain d N q).2.1).1.comp
      (continuous_id.smul continuous_const)
  refine ⟨q,fun t => ?_⟩
  let S : Set ℝ := {x | F x=D x}
  have hS : IsClosed S := isClosed_eq hFc hD
  have hs : ({0}ᶜ : Set ℝ) ⊆ S :=
    fun x hx => hNZ x (by simpa only [mem_compl_iff,mem_singleton_iff] using hx)
  have hh : closure ({0}ᶜ : Set ℝ) ⊆ S := closure_minimal hs hS
  rw [closure_compl_singleton] at hh
  exact hh (mem_univ t)

end TuranConvex
