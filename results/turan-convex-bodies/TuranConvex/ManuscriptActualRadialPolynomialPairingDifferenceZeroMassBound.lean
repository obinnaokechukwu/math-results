module
public import TuranConvex.ManuscriptActualNormalizedRadialPolynomialPairingFiniteJets
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open MeasureTheory Set Metric
open scoped ComplexConjugate BigOperators

namespace TuranConvex

public theorem manuscript_actual_radial_polynomial_pairing_difference_zero_mass_bound
    (d r : ℕ) (hd : 0 < d) (q : Fin (r+1) → ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → ℂ)
    (hU : Integrable U) (hV : Integrable V) (hU₂ : MemLp U 2 volume) (hV₂ : MemLp V 2 volume)
    (hUS : tsupport U ⊆ closedBall 0 1) (hVS : tsupport V ⊆ closedBall 0 1)
    (hUL : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (U ∘ L) =ᵐ[volume] U)
    (hVL : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (V ∘ L) =ᵐ[volume] V)
    (e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (u v : ℝ → ℂ) (huE : Function.Even u) (hvE : Function.Even v)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (B : ℝ) (hB : ∀ j : Fin (r+1),
      ‖iteratedDeriv (2*j.val) u 0 - iteratedDeriv (2*j.val) v 0‖ ≤ B) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let c := fun j : ℕ => ∫ θ : sphere (0 : E) 1, (inner ℝ (e : E) (θ : E))^(2*j) ∂σ
    let P := fun t : ℝ => ((b⁻¹ : ℝ) : ℂ) *
      compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity d r q)
        (t • (e : E))
    let L := fun z : ℝ → ℂ => (b * ((2 * Real.pi)^d)⁻¹) *
      (∫ ξ : E, (z ‖ξ‖ * conj (P ‖ξ‖)).re)
    (∀ ξ : E, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ) * u ‖ξ‖) →
    (∀ ξ : E, compareShapeVariation_manuscriptLiteralFourier V ξ = (b : ℂ) * v ‖ξ‖) →
    |L u - L v| ≤ (∑ j : Fin (r+1),
      |(q j - if j = 0 then 1 else 0) / c j.val|) * B := by
  intro E μ b σ c P L hUF hVF
  have hPu := manuscript_actual_normalized_radial_polynomial_pairing_finite_jets
    d r hd q U hU hU₂ hUS hUL e u huE hUF
  have hPv := manuscript_actual_normalized_radial_polynomial_pairing_finite_jets
    d r hd q V hV hV₂ hVS hVL e v hvE hVF
  let a : Fin (r+1) → ℝ := fun j => q j / c j.val
  let s : Fin (r+1) → ℝ := fun j => (-1)^j.val
  let Ju : Fin (r+1) → ℂ := fun j => iteratedDeriv (2*j.val) u 0
  let Jv : Fin (r+1) → ℂ := fun j => iteratedDeriv (2*j.val) v 0
  have hu : L u = ∑ j : Fin (r+1), a j * (s j * (Ju j).re) := hPu
  have hv : L v = ∑ j : Fin (r+1), a j * (s j * (Jv j).re) := hPv
  have hTerm (j : Fin (r+1)) :
      a j * (s j * (Ju j).re) - a j * (s j * (Jv j).re) =
        a j * (s j * (Ju j-Jv j).re) := by
    rw [Complex.sub_re,mul_sub,mul_sub]
  rw [hu,hv,← Finset.sum_sub_distrib]
  change |∑ j : Fin (r+1), (a j * (s j * (Ju j).re) - a j * (s j * (Jv j).re))| ≤ _
  simp_rw [hTerm]
  let term : Fin (r+1) → ℝ := fun j => a j * (s j * (Ju j-Jv j).re)
  let S : Finset (Fin (r+1)) := Finset.univ.erase 0
  let coeff : Fin (r+1) → ℝ := fun j => |(q j - if j = 0 then 1 else 0) / c j.val|
  have h00 : term 0 = 0 := by
    change a 0 * (s 0 * (iteratedDeriv (2*(0 : Fin (r+1)).val) u 0 -
      iteratedDeriv (2*(0 : Fin (r+1)).val) v 0).re) = 0
    simp only [Fin.val_zero,mul_zero,iteratedDeriv_zero,hu0,hv0,sub_zero,Complex.zero_re]
  have hErase : (∑ j : Fin (r+1), term j) = ∑ j ∈ S, term j := by
    have H := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (r+1))))
      (f := term) (Finset.mem_univ (0 : Fin (r+1)))
    rw [h00,add_zero] at H
    exact H.symm
  change |∑ j : Fin (r+1), term j| ≤ (∑ j : Fin (r+1), coeff j) * B
  rw [hErase]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  calc
    _ ≤ ∑ j ∈ S, |term j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, coeff j * B := by
      apply Finset.sum_le_sum
      intro j hj
      have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hs : |s j| = 1 := by
        change |(-1 : ℝ)^j.val| = 1
        rw [abs_pow,abs_neg,abs_one,one_pow]
      change |a j * (s j * (Ju j-Jv j).re)| ≤
        |(q j - if j = 0 then 1 else 0) / c j.val| * B
      rw [ite_eq_right hne,sub_zero,abs_mul,abs_mul,hs,one_mul]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hB j)) (abs_nonneg _)
    _ ≤ ∑ j : Fin (r+1), coeff j * B := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      intro j _ _
      exact mul_nonneg (abs_nonneg _) hB0
    _ = _ := by rw [← Finset.sum_mul]

end TuranConvex
