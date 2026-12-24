module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualFinitePolynomialStarSignedPolar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set Metric MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- The actual physical volume of the original full finite
polynomial support family is the true signed star determinant
integral divided by the ambient dimension. This pays the volume
normalization used for the original boundary prefactor. -/
public theorem manuscript_actual_finite_polynomial_signed_star_volume
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let A := fun (s : ℝ) (x : E) =>
      manuscriptStarHomogeneousDifferential (X s) x (fderiv ℝ (X s) (‖x‖⁻¹ • x))
    ∃ δ>0, ∀ s : ℝ, |s|<δ →
      μ.real (K s)=((d:ℝ)+1)⁻¹*(∫ w : S, (A s w.val).det ∂μ.toSphere) := by
  intro E S μ p G Y h X K A
  obtain ⟨δ,hδ,hPolar⟩ := manuscript_actual_finite_polynomial_star_signed_polar d m P he
  refine ⟨δ,hδ,?_⟩
  intro s hs
  let ν := μ.toSphere
  let J := Ioc (0:ℝ) 1
  let e := ((d:ℝ)+1)⁻¹
  have hP : (∫ x in K s, (1:ℂ) ∂μ) =
      ∫ w : S, (∫ r in J, (r^d*(A s w.val).det) • (1:ℂ)) ∂ν :=
    hPolar s hs (fun _ => 1) (fun _ => 1) continuous_const (fun _ _ _ => rfl)
  have hR : (∫ r in J, r^d)=e := by
    rw [← intervalIntegral.integral_of_le zero_le_one,integral_pow,
      one_pow,zero_pow (Nat.succ_ne_zero d),sub_zero,one_div]
  have hInner (w : S) : (∫ r in J, (r^d*(A s w.val).det) • (1:ℂ)) =
      Complex.ofReal (e*(A s w.val).det) := by
    simp only [Complex.real_smul,mul_one,integral_complex_ofReal]
    congr 1
    calc
      _ = ∫ r in J, ((A s w.val).det)*r^d :=
        integral_congr_ae (Filter.Eventually.of_forall (fun r => mul_comm _ _))
      _ = _ := by rw [integral_const_mul,hR,mul_comm]
  have hI : (∫ x in K s, (1:ℂ) ∂μ)=Complex.ofReal (μ.real (K s)) := by
    rw [integral_const,measureReal_restrict_apply_univ,Complex.real_smul,mul_one]
  rw [hI] at hP
  apply Complex.ofReal_injective
  calc
    _ = _ := hP
    _ = ∫ w : S, Complex.ofReal (e*(A s w.val).det) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall hInner)
    _ = _ := by rw [integral_complex_ofReal,integral_const_mul]


/-- The same signed star change of variables in the original normalized
sphere convention. Here b is the actual closed Euclidean unit-ball
volume, ν is the unnormalized surface Haar measure, and σ is precisely
ν divided by its total mass. No extra scaling factor appears. -/
public theorem manuscript_actual_finite_polynomial_signed_star_normalized_volume
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let A := fun (s : ℝ) (x : E) =>
      manuscriptStarHomogeneousDifferential (X s) x (fderiv ℝ (X s) (‖x‖⁻¹ • x))
    let b := μ.real (closedBall (0:E) 1)
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    ∃ δ>0, ∀ s : ℝ, |s|<δ →
      μ.real (K s) / b = ∫ w : S, (A s w.val).det ∂σ := by
  intro E S μ p G Y h X K A b ν σ
  obtain ⟨δ,hδ,hVolume⟩ := manuscript_actual_finite_polynomial_signed_star_volume d m P he
  refine ⟨δ,hδ,?_⟩
  intro s hs
  have hBall : μ.real (closedBall (0:E) 1) = μ.real (ball (0:E) 1) :=
    by
      change (μ (closedBall (0:E) 1)).toReal = (μ (ball (0:E) 1)).toReal
      exact congrArg ENNReal.toReal (MeasureTheory.Measure.addHaar_unitClosedBall_eq_addHaar_unitBall μ)
  have hMass : ν.real univ = ((d:ℝ)+1)*b := by
    change μ.toSphere.real univ = ((d:ℝ)+1)*μ.real (closedBall (0:E) 1)
    rw [Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin,Nat.cast_add,Nat.cast_one,← hBall]
  calc
    μ.real (K s) / b = (((d:ℝ)+1)⁻¹*(∫ w : S, (A s w.val).det ∂ν))/b := by
      rw [hVolume s hs]
    _ = (ν.real univ)⁻¹*(∫ w : S, (A s w.val).det ∂ν) := by
      rw [hMass,div_eq_mul_inv,mul_inv_rev]
      let v : ℝ := ∫ w : S, (A s w.val).det ∂ν
      change ((((d : ℝ)+1)⁻¹ * v) * b⁻¹) = (b⁻¹ * ((d : ℝ)+1)⁻¹) * v
      exact (mul_comm (((d : ℝ)+1)⁻¹ * v) b⁻¹).trans
        (mul_assoc b⁻¹ ((d : ℝ)+1)⁻¹ v).symm
    _ = _ := by
      change (ν univ).toReal⁻¹*(∫ w : S, (A s w.val).det ∂ν) =
        ∫ w : S, (A s w.val).det ∂((ν univ)⁻¹ • ν)
      rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]

end TuranConvex
