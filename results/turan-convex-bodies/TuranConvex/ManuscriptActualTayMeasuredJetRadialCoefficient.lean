module

public import TuranConvex.ManuscriptActualTayMeasuredLatitudeJet
public import TuranConvex.ManuscriptActualEvenAxialTransformRealizedByBallPolynomial
import TuranConvex.ManuscriptActualFiniteLatitudeFrequencyPolynomialToBallSlice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Set Metric MeasureTheory Polynomial
open scoped BigOperators

namespace TuranConvex

/-- From the actual measured angular-frequency jet of the manuscript
to a true radial ball polynomial for the ordinary Taylor coefficient
of order j. The only analytic inputs are continuity and evenness of
the original ordinary jet. No radial representation is hypothesized;
the real polynomial is obtained from the bounded-degree angular
witness, physical m=d−1 weight, endpoint transfers and actual slice
inversion. The factorial is included exactly once. -/
public theorem manuscript_actual_tay_measured_jet_radial_coefficient
    (d m : ℕ) (hd : 0<d) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) (j : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let p := fun i (x : E) => MvPolynomial.eval x.ofLp (P i)
    let h := fun (s : ℝ) (x : E) => 1+∑ i : Fin m, s^(i.val+1)*p i x
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    let J := fun (θ : S) (t : ℝ) => iteratedDeriv j (fun u => ψ u t θ) 0
    (∀ θ, Continuous (J θ)) →
    (∀ θ, Function.Even (J θ)) →
    ∃ r : ℕ, ∀ θ : S, ∃ q : Fin (r+1) → ℝ, ∀ t : ℝ,
      ((j.factorial:ℝ)⁻¹) • J θ t=
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r q) (t • θ.val) := by
  classical
  intro E S μ p h K ψ J hJC hJE
  obtain ⟨N,hN⟩ := manuscript_actual_tay_measured_latitude_jet d m hd P he j
  let r := N+2*j
  refine ⟨r,fun θ => ?_⟩
  obtain ⟨F,hF,⟨Q₀,hQ₀,hQeq⟩,_,hPole,hJet⟩ := hN θ
  choose C hC hCP using (fun a : Fin j => hPole a.succ)
  let A := fun a : Fin j => F a.succ
  let β : ℝ := (((d-1:ℕ):ℝ)-1)/2
  obtain ⟨R,hR,hValue⟩ :=
    manuscript_actual_finite_latitude_frequency_polynomial_to_ball_slice
      (d-1) j N Q₀ hQ₀ A (fun a => hF a.succ) C (fun a => hCP a)
  have hD : 2≤d+1 := by omega
  have hWeight : β+1=(((d+1:ℕ):ℝ)-1)/2 := by
    dsimp only [β]
    rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_add]
    norm_num ; ring
  have hAxial (t : ℝ) (ht : t≠0) :
      J θ t=∫ y in (-1:ℝ)..1, Complex.exp (Complex.I*Complex.ofReal (-(t*y)))*
        Complex.ofReal ((1-y^2)^((((d+1:ℕ):ℝ)-1)/2)*R.eval y) := by
    let z := Complex.I*Complex.ofReal (-t)
    have htC : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht
    have hz : z≠0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ht))
    have hInv : Complex.I/Complex.ofReal t=z⁻¹ := by
      rw [← one_div]
      apply (div_eq_div_iff htC hz).2
      simp only [z,←mul_assoc,Complex.I_mul_I,Complex.ofReal_neg,neg_one_mul,neg_neg,one_mul]
    have h0 :
        (∫ y in (-1:ℝ)..1, Complex.ofReal ((1-y^2)^β)*
          (Complex.exp (z*Complex.ofReal y)*Complex.ofReal ((F 0).eval y)))=
        ∫ y in (-1:ℝ)..1, Complex.exp (z*Complex.ofReal y)*
          Complex.ofReal (y*(1-y^2)^β*Q₀.eval (y^2)) := by
      apply intervalIntegral.integral_congr
      intro y _
      change Complex.ofReal ((1-y^2)^β)*
        (Complex.exp (z*Complex.ofReal y)*Complex.ofReal ((F 0).eval y)) =
        Complex.exp (z*Complex.ofReal y)*Complex.ofReal (y*(1-y^2)^β*Q₀.eval (y^2))
      rw [hQeq y]
      simp only [Complex.ofReal_mul]
      ring
    have h1 (a : Fin j) :
        (∫ y in (-1:ℝ)..1, Complex.ofReal ((1-y^2)^β)*
          (Complex.exp (z*Complex.ofReal y)*Complex.ofReal ((F a.succ).eval y)))=
        ∫ y in (-1:ℝ)..1, Complex.exp (z*Complex.ofReal y)*
          Complex.ofReal ((1-y^2)^β*(A a).eval y) := by
      apply intervalIntegral.integral_congr
      intro y _
      simp only [A,Complex.ofReal_mul]
      ring
    have H := hJet t ht
    change J θ t=(Complex.I/Complex.ofReal t)*∑ p : Fin (j+1), z^p.val*
      (∫ y in (-1:ℝ)..1, Complex.ofReal ((1-y^2)^β)*
        (Complex.exp (z*Complex.ofReal y)*Complex.ofReal ((F p).eval y))) at H
    rw [Fin.sum_univ_succ] at H
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ] at H
    rw [hInv,h0] at H
    simp_rw [h1] at H
    have Hv := hValue z hz
    change z⁻¹*((∫ y in (-1:ℝ)..1, Complex.exp (z*Complex.ofReal y)*
        Complex.ofReal (y*(1-y^2)^β*Q₀.eval (y^2)))+
      ∑ a:Fin j, z^(a.val+1)*(∫ y in (-1:ℝ)..1, Complex.exp (z*Complex.ofReal y)*
        Complex.ofReal ((1-y^2)^β*(A a).eval y)))=
        ∫ y in (-1:ℝ)..1, Complex.exp (z*Complex.ofReal y)*
          Complex.ofReal ((1-y^2)^(β+1)*R.eval y) at Hv
    rw [H,Hv,hWeight]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [z,Complex.ofReal_neg,Complex.ofReal_mul,neg_mul,mul_neg]
    ring
  let c : ℝ := (j.factorial:ℝ)⁻¹
  let R' := Polynomial.C c*R
  let T := fun t : ℝ => Complex.ofReal c*J θ t
  have hR' : R'.natDegree≤2*r :=
    (Polynomial.natDegree_C_mul_le _ _).trans (hR.trans (by omega))
  have hEven : Function.Even T := by
    intro t
    change Complex.ofReal c*J θ (-t)=Complex.ofReal c*J θ t
    rw [hJE θ t]
  have hCont : Continuous T := continuous_const.mul (hJC θ)
  have hT (t : ℝ) (ht : t≠0) :
      T t=∫ y in (-1:ℝ)..1, Complex.exp (Complex.I*Complex.ofReal (-(t*y)))*
        Complex.ofReal ((1-y^2)^((((d+1:ℕ):ℝ)-1)/2)*R'.eval y) := by
    change Complex.ofReal c*J θ t=_
    rw [hAxial t ht,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [R',Polynomial.eval_mul,Polynomial.eval_C,Complex.ofReal_mul]
    ring
  have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
  obtain ⟨q,hq⟩ := manuscript_actual_even_axial_transform_realized_by_ball_polynomial
    (d+1) r hD θ.val hθ R' hR' T hEven hCont hT
  refine ⟨q,fun t => ?_⟩
  simpa only [Complex.real_smul,T,c] using hq t

end TuranConvex
