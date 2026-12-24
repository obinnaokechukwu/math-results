module

public import TuranConvex.ManuscriptTayActualTransverseParityAverage
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open Metric Set MeasureTheory Polynomial

namespace TuranConvex

/-- Transport the true angular coefficient vanishing bound
through its actual transverse spherical integral. The only
factor introduced is the actual finite transverse sphere mass. -/
public theorem manuscript_tay_actual_transverse_average_bound
    (D p : ℕ) (Q : MvPolynomial (Fin D) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) (hθ : ‖θ‖=1) (C : ℝ)
    (hQ : ∀ η : EuclideanSpace ℝ (Fin D), ‖η‖=1 → inner ℝ θ η=0 →
      ∀ y z : ℝ, z^2=1-y^2 → ‖y • θ+z • η‖=1 →
        |MvPolynomial.eval (y • θ+z • η).ofLp Q|≤C*(1-y^2)^p) :
    let E := EuclideanSpace ℝ (Fin D)
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let ν := (volume : Measure W).toSphere
    let u := fun y (ω : S) => y • θ+Real.sqrt (1-y^2) • (ω.val:E)
    ∀ y∈Ioo (-1:ℝ) 1,
      |∫ ω : S,MvPolynomial.eval (u y ω).ofLp Q ∂ν|≤
        (C*ν.real univ)*(1-y^2)^p := by
  intro E W S ν u y hy
  let f := fun ω : S => MvPolynomial.eval (u y ω).ofLp Q
  have hNonneg : 0≤1-y^2 := by
    have hh : 0<(1-y)*(1+y) :=
      mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1])
    nlinarith only [hh]
  have hInc : Continuous (fun ω : S => (ω.val:E)) :=
    (continuous_subtypeVal : Continuous (fun x : W => (x:E))).comp continuous_subtypeVal
  have hU : Continuous (u y) := by
    change Continuous (fun ω : S => y • θ+Real.sqrt (1-y^2) • (ω.val:E))
    exact (continuous_const : Continuous (fun _ : S => y • θ)).add
      ((continuous_const : Continuous (fun _ : S => Real.sqrt (1-y^2))).smul hInc)
  have hPoly (P : MvPolynomial (Fin D) ℝ) : Continuous (fun x : E => MvPolynomial.eval x.ofLp P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simpa only [MvPolynomial.eval_C] using
        (continuous_const : Continuous (fun _ : E => c))
    | add P Q hP hQ =>
        have hEq : (fun x : E => MvPolynomial.eval x.ofLp (P+Q)) =
            (fun x : E => MvPolynomial.eval x.ofLp P) +
              (fun x : E => MvPolynomial.eval x.ofLp Q) := by
          funext x
          rw [map_add,Pi.add_apply]
        rw [hEq]
        exact hP.add hQ
    | mul_X P i hP =>
        have hEq : (fun x : E => MvPolynomial.eval x.ofLp (P*MvPolynomial.X i)) =
            (fun x : E => MvPolynomial.eval x.ofLp P) *
              ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) := by
          funext x
          rw [map_mul,MvPolynomial.eval_X,Pi.mul_apply,PiLp.proj_apply]
        rw [hEq]
        exact hP.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hf : Continuous f := (hPoly Q).comp hU
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:W) 1)
  have hI : Integrable f ν := hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hB (ω : S) : |f ω|≤C*(1-y^2)^p := by
    have hv : ‖(ω.val:E)‖=1 := mem_sphere_zero_iff_norm.mp ω.property
    have hp : inner ℝ θ (ω.val:E)=0 := ω.val.property
    have hW : ‖u y ω‖=1 :=
      (actualLatitudeChartPoint θ hθ (ω.val:E) hv hp 1 y zero_lt_one hy.1 hy.2).1
    exact hQ (ω.val:E) hv hp y (Real.sqrt (1-y^2)) (Real.sq_sqrt hNonneg) hW
  calc
    |∫ ω : S,f ω ∂ν|≤∫ ω : S,|f ω| ∂ν := abs_integral_le_integral_abs
    _≤∫ _ : S,C*(1-y^2)^p ∂ν := integral_mono hI.abs (integrable_const _) hB
    _=(C*ν.real univ)*(1-y^2)^p := by rw [integral_const,smul_eq_mul]; ring

end TuranConvex
