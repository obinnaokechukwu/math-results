module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TuranConvex.ManuscriptPhysicalFourierOrthogonalCovariance
import Mathlib.Analysis.Normed.Operator.LinearIsometry

open MeasureTheory Set Metric
open scoped BigOperators Nat

namespace TuranConvex

public theorem manuscript_actual_tay_ordinary_jets_even
    (d m : ℕ)
    (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ),
      MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let S := sphere (0:E) 1
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ : E => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∀ (j : ℕ) (θ : S),
      Function.Even (fun t : ℝ => iteratedDeriv j (fun u : ℝ => ψ u t θ) 0) := by
  classical
  intro E μ S h K ψ
  have hEven (s : ℝ) (x : E) : h s (-x)=h s x := by
    change 1+∑ j:Fin m,s^(j.val+1)*MvPolynomial.eval (fun i=>-x.ofLp i) (P j)=
      1+∑ j:Fin m,s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    simp only [he]
  have hNeg (s : ℝ) (x : E) (hx : x∈K s) : -x∈K s := by
    change ∀ θ : S, inner ℝ x θ.val≤h s θ.val at hx
    change ∀ θ : S, inner ℝ (-x) θ.val≤h s θ.val
    intro θ
    let η : S := ⟨-θ.val,mem_sphere_zero_iff_norm.mpr
      (by rw [norm_neg,mem_sphere_zero_iff_norm.mp θ.property])⟩
    have hc := hx η
    change inner ℝ x (-θ.val)≤h s (-θ.val) at hc
    rw [inner_neg_right,hEven] at hc
    rwa [inner_neg_left]
  have hψEven (s t : ℝ) (θ : S) : ψ s (-t) θ=ψ s t θ := by
    let f := (K s).indicator (fun _ : E => Complex.ofReal ((μ.real (K s))⁻¹))
    let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let v : E := (t/h s θ.val) • θ.val
    have hLv : L v = ((-t/h s θ.val) • θ.val) := by
      change -((t/h s θ.val) • θ.val) = ((-t/h s θ.val) • θ.val)
      rw [neg_div,neg_smul]
    have hF (x : E) : f (L x)=f x := by
      change f (-x)=f x
      have hx' : -x∈K s ↔ x∈K s :=
        ⟨fun hx => by simpa only [neg_neg] using hNeg s (-x) hx,
          hNeg s x⟩
      by_cases hx : x∈K s
      · simp only [f,indicator_of_mem hx,indicator_of_mem (hx'.mpr hx)]
      · simp only [f,indicator_of_notMem hx,indicator_of_notMem (mt hx'.mp hx)]
    have hc := manuscript_physical_fourier_integral_orthogonal_covariance L f v (-1)
    rw [hLv] at hc
    simp only [neg_one_mul] at hc
    change compareShapeVariation_manuscriptLiteralFourier f ((-t/h s θ.val) • θ.val) =
      compareShapeVariation_manuscriptLiteralFourier f v
    simp only [compareShapeVariation_manuscriptLiteralFourier]
    refine hc.symm.trans ?_
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change Complex.exp ((↑(-inner ℝ x v) : ℂ)*Complex.I)*f (L x) =
        Complex.exp ((↑(-inner ℝ x v) : ℂ)*Complex.I)*f x
      rw [hF x]
  have hJE (j : ℕ) (θ : S) :
      Function.Even (fun t : ℝ => iteratedDeriv j (fun u : ℝ => ψ u t θ) 0) := by
    intro t
    change iteratedDeriv j (fun u : ℝ => ψ u (-t) θ) 0 =
      iteratedDeriv j (fun u : ℝ => ψ u t θ) 0
    rw [show (fun u : ℝ => ψ u (-t) θ) = (fun u : ℝ => ψ u t θ) from
      funext (fun u => hψEven u t θ)]
  exact hJE

end TuranConvex
