module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
import TuranConvex.ManuscriptActualFinitePolynomialNormalizedPhaseSmooth
import TuranConvex.ManuscriptActualFinitePolynomialBulkAmplitudeSmooth
import TuranConvex.ManuscriptActualFinitePolynomialStarSignedPolar
import TuranConvex.ManuscriptActualPolynomialSupportFamily
import TuranConvex.ManuscriptJointBulkFourierKernelContDiff
import TuranConvex.ManuscriptFixedSignedStarNormalizedFourierBulk

open Set Metric MeasureTheory
open scoped BigOperators ContDiff
namespace TuranConvex

/-- Exact compact-domain bulk representation of the same original
normalized profile for ALL real t. The literal smooth kernel persists
at t=0, so the low-frequency estimate never uses boundary division. -/
public theorem manuscript_actual_finite_polynomial_fourier_bulk_smooth_kernel
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let ν := μ.toSphere.prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))
    let U := ℝ × ℝ × E × E × ℝ
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∃ F : U → ℂ, (∀ n : ℕ, ContDiff ℝ n F) ∧ ∃ δ>0, ∀ s : ℝ, |s|<δ →
      ∀ θ : S, ∀ t : ℝ, ψ s t θ=∫ wr : S × ℝ, F (s,t,θ.val,wr.1.val,wr.2) ∂ν := by
  intro E S μ ν U h K ψ
  obtain ⟨q,hq,a,ha,hQ⟩ := manuscript_actual_finite_polynomial_normalized_phase_smooth d m P he
  obtain ⟨A,hA,b,hb,hAeq⟩ := manuscript_actual_finite_polynomial_bulk_amplitude_smooth d m P he
  obtain ⟨c,hc,hPolar⟩ := manuscript_actual_finite_polynomial_star_signed_polar d m P he
  obtain ⟨e,he₀,hBody⟩ := manuscript_actual_polynomial_support_family (d+1) m P he
  let F := fun u : U =>
    Complex.ofReal (u.2.2.2.2^d*A (u.1,u.2.2.2.1)) *
      Complex.exp (Complex.I*Complex.ofReal (-(u.2.1*u.2.2.2.2*q (u.1,u.2.2.1,u.2.2.2.1))))
  have hF : ∀ n : ℕ, ContDiff ℝ n F :=
    manuscript_joint_bulk_fourier_kernel_contDiff d q A hq hA
  refine ⟨F,hF,min a (min b (min c e)),lt_min ha (lt_min hb (lt_min hc he₀)),?_⟩
  intro s hs θ t
  have hsa := hs.trans_le (min_le_left a (min b (min c e)))
  have hs₁ := hs.trans_le (min_le_right a (min b (min c e)))
  have hsb := hs₁.trans_le (min_le_left b (min c e))
  have hs₂ := hs₁.trans_le (min_le_right b (min c e))
  have hsc := hs₂.trans_le (min_le_left c e)
  have hse := hs₂.trans_le (min_le_right c e)
  have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
  let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) •
    (MvPolynomial.eval x.ofLp (P j) • x+compareShapeVariation_polynomialTangentGradient (d+1) (P j) x)
  let D := fun w : S =>
    (manuscriptStarHomogeneousDifferential (X s) w.val (fderiv ℝ (X s) (‖w.val‖⁻¹ • w.val))).det
  let q₀ := fun w : S => q (s,θ.val,w.val)
  let a₀ := fun w : S => A (s,w.val)
  have hq₀ : Continuous q₀ :=
    (hq 0).continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_subtypeVal))
  have ha₀ : Continuous a₀ :=
    (hA 0).continuous.comp (continuous_const.prodMk continuous_subtypeVal)
  have hQ₀ (w : S) : q₀ w=inner ℝ θ.val (X s w.val)/h s θ.val :=
    hQ s hsa θ.val w.val hθ
  have hA₀ (w : S) : a₀ w=(μ.real (K s))⁻¹*D w := hAeq s hsb w
  have hK₀ : MeasurableSet (K s) := (hBody s hse).1.isClosed.measurableSet
  exact manuscript_fixed_signed_star_normalized_fourier_bulk d (K s) θ.val t (h s θ.val)
    (fun w : S => X s w.val) D q₀ a₀ hK₀ hq₀ ha₀ hQ₀ hA₀ (hPolar s hsc)

end TuranConvex
