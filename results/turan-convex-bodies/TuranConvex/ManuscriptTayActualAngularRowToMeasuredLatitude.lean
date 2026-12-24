module

public import TuranConvex.ManuscriptActualSphericalHaarLatitude
public import TuranConvex.ManuscriptActualLatitudeDensityInterval
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Metric MeasureTheory Polynomial
open scoped ENNReal

namespace TuranConvex

/-- Exact measured average of one physical angular polynomial
row with its actual exponential factor. No independently chosen
latitude measure or normalization factor is used. -/
public theorem manuscript_tay_actual_angular_row_to_measured_latitude
    (D : ℕ) (hD : 2≤D) (θ : EuclideanSpace ℝ (Fin D)) (hθ : ‖θ‖=1)
    (Q : MvPolynomial (Fin D) ℝ) (T : Polynomial ℝ) (z : ℂ) :
    let E := EuclideanSpace ℝ (Fin D)
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let ν := (volume : Measure W).toSphere
    let m := Module.finrank ℝ W-1
    let u := fun y (ω : S) => y • θ+Real.sqrt (1-y^2) • (ω.val:E)
    (∀ y, 0≤1-y^2 → T.eval y=∫ ω : S,MvPolynomial.eval (u y ω).ofLp Q ∂ν) →
    (∫ w : sphere (0:E) 1,Complex.exp (z*Complex.ofReal (inner ℝ θ w.val))*
      Complex.ofReal (MvPolynomial.eval w.val.ofLp Q) ∂(volume : Measure E).toSphere) =
      ∫ y in (-1:ℝ)..1, Complex.ofReal ((1-y^2)^(((m:ℝ)-1)/2))*
        (Complex.exp (z*Complex.ofReal y)*Complex.ofReal (T.eval y)) := by
  intro E W S ν m u hT
  have hDim : 2≤Module.finrank ℝ E := by simpa [E] using hD
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ)
    (lt_of_lt_of_le zero_lt_two hDim)
  let f := fun x : E => Complex.exp (z*Complex.ofReal (inner ℝ θ x))*
    Complex.ofReal (MvPolynomial.eval x.ofLp Q)
  have hPoly (P : MvPolynomial (Fin D) ℝ) : Continuous (fun x : E => MvPolynomial.eval x.ofLp P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simpa only [MvPolynomial.eval_C] using
        (continuous_const : Continuous (fun _ : E => c))
    | add P Q hP hQ =>
        apply (hP.add hQ).congr
        intro x
        rw [Pi.add_apply,map_add]
    | mul_X P i hP =>
        apply (hP.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).congr
        intro x
        rw [Pi.mul_apply,map_mul,MvPolynomial.eval_X]
        exact congrArg (fun a : ℝ => MvPolynomial.eval x.ofLp P*a)
          (PiLp.proj_apply (𝕜 := ℝ) 2 (fun _ : Fin D => ℝ) i x)
  have hf : Continuous f :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
      (Complex.continuous_ofReal.comp (hPoly Q))
  let Y := Ioo (-1:ℝ) 1
  let k := fun y : ℝ => Real.sqrt (1-y^2)
  let β := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal (k y^m/k y))
  let F := fun y => ∫ ω : S,f (u y ω) ∂ν
  have hLat : (∫ w : sphere (0:E) 1,f w.val ∂(volume : Measure E).toSphere)=
      ∫ y,F y ∂β := manuscript_actual_spherical_haar_latitude hDim θ hθ f hf
  have hBy : ∀ᵐ y ∂β,y∈Y :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hAx (y : ℝ) (ω : S) : inner ℝ θ (u y ω)=y := by
    have hp : inner ℝ θ (ω.val:E)=0 := ω.val.property
    rw [show u y ω=y • θ+Real.sqrt (1-y^2) • (ω.val:E) from rfl,
      inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hθ,one_pow,hp,mul_one,mul_zero,add_zero]
  let G := fun y : ℝ => Complex.exp (z*Complex.ofReal y)*Complex.ofReal (T.eval y)
  have hFG : F=ᵐ[β]G := by
    filter_upwards [hBy] with y hy
    have hRad : 0≤1-y^2 := by
      have hh : 0<(1-y)*(1+y) :=
        mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1])
      nlinarith only [hh]
    change (∫ ω : S,f (u y ω) ∂ν)=G y
    rw [show (fun ω : S => f (u y ω))=(fun ω =>
      Complex.exp (z*Complex.ofReal y)*Complex.ofReal (MvPolynomial.eval (u y ω).ofLp Q)) by
      funext ω
      simp only [f,hAx],integral_const_mul]
    change _=Complex.exp (z*Complex.ofReal y)*Complex.ofReal (T.eval y)
    apply congrArg (fun v : ℂ => Complex.exp (z*Complex.ofReal y)*v)
    calc
      _ = Complex.ofReal (∫ ω : S, MvPolynomial.eval (u y ω).ofLp Q ∂ν) :=
        integral_complex_ofReal (μ:=ν) (f:=fun ω : S => MvPolynomial.eval (u y ω).ofLp Q)
      _ = _ := congrArg Complex.ofReal (hT y hRad).symm
  calc
    _=∫ y,F y ∂β := hLat
    _=∫ y,G y ∂β := integral_congr_ae hFG
    _=_ := manuscript_actual_latitude_density_eq_rpow_interval m G

end TuranConvex
