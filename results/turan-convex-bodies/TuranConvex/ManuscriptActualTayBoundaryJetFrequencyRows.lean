module

public import TuranConvex.ManuscriptActualFinitePolynomialFourierBoundarySmoothRows
public import TuranConvex.ManuscriptActualCompactParameterIntegralIteratedDeriv
public import TuranConvex.ManuscriptExponentialParameterDerivativeFrequencyPolynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open Set Metric MeasureTheory Filter
open scoped BigOperators ContDiff Topology

namespace TuranConvex

/-- The genuine ordinary Taylor derivative of the literal
normalized Fourier profile is the actual compact sphere
integral of the analytic frequency-polynomial coefficients.
Only t≠0 is needed; the high-frequency decay threshold is
irrelevant to this exact representation. -/
public theorem manuscript_actual_tay_boundary_jet_frequency_rows
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let U := ℝ × E × E
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∃ q a : U → ℝ, (∀ n : ℕ, ContDiff ℝ n q ∧ ContDiff ℝ n a) ∧
      (∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ θ : S,
        (∀ w : E, q (s,θ.val,w)=inner ℝ θ.val (X s w)/h s θ.val) ∧
        (∀ w : S,
          let n := (innerSL ℝ w.val).toLinearMap
          let projT := (LinearMap.id : E →ₗ[ℝ] E)-n.smulRight w.val
          let M := ((fderiv ℝ (X s) w.val).toLinearMap.comp projT)+n.smulRight w.val
          a (s,θ.val,w.val)=h s θ.val*(μ.real (K s))⁻¹*inner ℝ θ.val w.val*M.det)) ∧
      ∀ (j : ℕ) (θ : S) (t : ℝ), t≠0 →
        let z := Complex.I*Complex.ofReal (-t)
        iteratedDeriv j (fun u => ψ u t θ) 0=
          (Complex.I/Complex.ofReal t)*(∫ w : S,
            Complex.exp (z*Complex.ofReal (inner ℝ θ.val w.val))*
            (∑ p ∈ Finset.range (j+1), z^p*
              manuscriptExpParamCoeff (fun u => q (u,θ.val,w.val))
                (fun u => Complex.ofReal (a (u,θ.val,w.val))) j p 0) ∂μ.toSphere) := by
  intro E S μ U p G h X K ψ
  obtain ⟨q,a,hSm,b,hb,hRow⟩ :=
    manuscript_actual_finite_polynomial_fourier_boundary_smooth_rows d m P he
  refine ⟨q,a,hSm,⟨b,hb,fun s hs θ => ⟨(hRow s hs θ).1,(hRow s hs θ).2.1⟩⟩,?_⟩
  intro j θ t ht₀ z
  let f := fun u : ℝ × E × E =>
    Complex.exp (z*Complex.ofReal (q u))*Complex.ofReal (a u)
  let G₁ := fun w : S => (θ.val,w.val)
  let σ := μ.toSphere
  let T := fun s : ℝ => ∫ w : S, f (s,G₁ w) ∂σ
  let F := fun w : S => iteratedDeriv j (fun u : ℝ => f (u,G₁ w)) 0
  have hf (n : ℕ) : ContDiff ℝ n f :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hSm n).1)).cexp).mul
      (Complex.ofRealCLM.contDiff.comp (hSm n).2)
  let W := ({θ.val} : Set E) ×ˢ S
  have hW : IsCompact W := isCompact_singleton.prod (isCompact_sphere _ _)
  have hG : Continuous G₁ := continuous_const.prodMk continuous_subtypeVal
  have hGA : ∀ᵐ w ∂σ, G₁ w∈W :=
    Filter.Eventually.of_forall (fun w => ⟨mem_singleton _,w.property⟩)
  have hTD := manuscript_actual_compact_parameter_integral_iterated_deriv σ G₁ hG W hW hGA f hf j
  let k := Complex.I/Complex.ofReal t
  have h0b : |(0:ℝ)|<b := by simpa using hb
  have hN : ∀ᶠ u in 𝓝 (0:ℝ), |u|<b :=
    (continuous_abs.continuousAt.tendsto).eventually (Iio_mem_nhds h0b)
  have hT : (fun u => ψ u t θ) =ᶠ[𝓝 (0:ℝ)] (fun u => k*T u) := by
    filter_upwards [hN] with u hu
    have hh := (hRow u hu θ).2.2 t ht₀
    change ψ u t θ=k*(∫ w : S,
      Complex.exp (Complex.I*Complex.ofReal (-(t*q (u,θ.val,w.val))))*
        Complex.ofReal (a (u,θ.val,w.val)) ∂σ) at hh
    rw [hh]
    apply congrArg (fun y : ℂ => k*y)
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    change Complex.exp (Complex.I*Complex.ofReal (-(t*q (u,θ.val,w.val))))*
      Complex.ofReal (a (u,θ.val,w.val))=
      Complex.exp (z*Complex.ofReal (q (u,θ.val,w.val)))*Complex.ofReal (a (u,θ.val,w.val))
    rw [show -(t*q (u,θ.val,w.val))=(-t)*q (u,θ.val,w.val) from (neg_mul _ _).symm,
      Complex.ofReal_mul,← mul_assoc]
  have hJet : iteratedDeriv j (fun u => ψ u t θ) 0=k*(∫ w : S, F w ∂σ) := by
    rw [(hT.iteratedDeriv j).self_of_nhds,iteratedDeriv_const_mul_field,hTD.1 0]
  rw [hJet]
  apply congrArg (fun v : ℂ => k*v)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  have hMap (n : ℕ) : ContDiff ℝ n (fun u : ℝ => (u,θ.val,w.val)) :=
    contDiff_id.prodMk contDiff_const
  have hq (n : ℕ) : ContDiff ℝ n (fun u => q (u,θ.val,w.val)) := (hSm n).1.comp (hMap n)
  have ha (n : ℕ) : ContDiff ℝ n (fun u => Complex.ofReal (a (u,θ.val,w.val))) :=
    Complex.ofRealCLM.contDiff.comp ((hSm n).2.comp (hMap n))
  have H := (manuscript_exponential_parameter_derivative_frequency_polynomial
    (fun u => q (u,θ.val,w.val)) (fun u => Complex.ofReal (a (u,θ.val,w.val))) hq ha j).2.2 z 0
  have hQ₀ : q (0,θ.val,w.val)=inner ℝ θ.val w.val := by
    rw [(hRow 0 h0b θ).1 w.val]
    simp
  change F w=_
  rw [show F w=iteratedDeriv j (fun u => Complex.exp
    (z*Complex.ofReal (q (u,θ.val,w.val)))*Complex.ofReal (a (u,θ.val,w.val))) 0 from rfl,
    H,hQ₀]

end TuranConvex
