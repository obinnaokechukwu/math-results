module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TuranConvex.ManuscriptContinuousUnitRadialProductIntegrable
import Mathlib.Tactic.Ring

open Set Metric MeasureTheory
namespace TuranConvex

/-- Exact fixed signed star row of the physical normalized Fourier
profile. Its only geometric premise is the actual measured signed
star integral rule, already proved for the literal polynomial body.
Phase and inverse-volume amplitude equalities are supplied from
that same body's true current smooth providers. No differentiability
or Fourier decay is assumed here. -/
public theorem manuscript_fixed_signed_star_normalized_fourier_bulk
    (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let ν := μ.toSphere.prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))
    ∀ (K : Set E) (θ : E) (t H : ℝ) (X : S→E) (D q a : S→ℝ),
      MeasurableSet K → Continuous q → Continuous a →
      (∀ w : S, q w=inner ℝ θ (X w)/H) →
      (∀ w : S, a w=(μ.real K)⁻¹*D w) →
      (∀ (f : E→ℂ) (g : S×ℝ→ℂ), Continuous g →
        (∀ (w : S) (r : ℝ), 0<r → f (r • X w)=g (w,r)) →
        (∫ x in K, f x ∂μ)=
          ∫ w : S, (∫ r in Ioc (0:ℝ) 1, (r^d*D w) • g (w,r)) ∂μ.toSphere) →
      compareShapeVariation_manuscriptLiteralFourier
        (K.indicator (fun _ => Complex.ofReal ((μ.real K)⁻¹))) ((t/H) • θ) =
        ∫ wr : S×ℝ, Complex.ofReal (wr.2^d*a wr.1) *
          Complex.exp (Complex.I*Complex.ofReal (-(t*wr.2*q wr.1))) ∂ν := by
  intro E S μ ν K θ t H X D q a hK hqC haC hq ha hPolar
  let C := Complex.ofReal ((μ.real K)⁻¹)
  let ξ := (t/H) • θ
  let f := fun x : E => Complex.exp (Complex.ofReal (-inner ℝ x ξ)*Complex.I)*C
  let g := fun wr : S×ℝ =>
    Complex.exp (Complex.I*Complex.ofReal (-(t*wr.2*q wr.1)))*C
  let B := fun wr : S×ℝ => Complex.ofReal (wr.2^d*a wr.1) *
    Complex.exp (Complex.I*Complex.ofReal (-(t*wr.2*q wr.1)))
  have hPhase : Continuous (fun wr : S×ℝ => Complex.exp
      (Complex.I*Complex.ofReal (-(t*wr.2*q wr.1)))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_snd).mul (hqC.comp continuous_fst)).neg))
  have hg : Continuous g := hPhase.mul continuous_const
  have hPull (w : S) (r : ℝ) (_hr : 0<r) : f (r • X w)=g (w,r) := by
    change Complex.exp (Complex.ofReal (-inner ℝ (r • X w) ((t/H) • θ))*Complex.I)*C=
      Complex.exp (Complex.I*Complex.ofReal (-(t*r*q w)))*C
    have hSwap : inner ℝ (X w) θ=inner ℝ θ (X w) := real_inner_comm _ _
    rw [real_inner_smul_left,real_inner_smul_right,hSwap,hq w]
    have hArg : -(r*((t/H)*inner ℝ θ (X w)))=
        -(t*r*(inner ℝ θ (X w)/H)) := by ring
    rw [hArg,mul_comm _ Complex.I]
  have hMass : compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ => C)) ξ=∫ x in K, f x ∂μ := by
    rw [← integral_indicator hK]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change Complex.exp (Complex.ofReal (-inner ℝ x ξ)*Complex.I)*(K.indicator (fun _ => C) x)=_
    by_cases hx : x∈K
    · rw [indicator_of_mem hx,indicator_of_mem hx]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  have hBc : Continuous B :=
    (Complex.continuous_ofReal.comp ((continuous_snd.pow d).mul (haC.comp continuous_fst))).mul hPhase
  have hI : Integrable B ν :=
    manuscript_continuous_unit_radial_product_integrable μ.toSphere B hBc
  change compareShapeVariation_manuscriptLiteralFourier (K.indicator (fun _ => C)) ξ=∫ wr, B wr ∂ν
  rw [hMass,hPolar f g hg hPull,integral_prod _ hI]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro r
  change (r^d*D w) • (Complex.exp (Complex.I*Complex.ofReal (-(t*r*q w)))*C) =
    Complex.ofReal (r^d*a w)*Complex.exp (Complex.I*Complex.ofReal (-(t*r*q w)))
  rw [ha w]
  simp only [C,Complex.real_smul,Complex.ofReal_mul]
  ring

end TuranConvex
