module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptActualFinitePolynomialFourierClaim1
import TuranConvex.ManuscriptActualTayUniformStrongRemainderOfClaim1
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped BigOperators Nat

namespace TuranConvex

public theorem manuscript_actual_tay_ordinary_jet_decay
    (d m k : ℕ) (hd : 0<d)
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
    let F := fun (j : Fin k) (θ : S) (t : ℝ) =>
      (((j.val+1)! : ℝ)⁻¹) • iteratedDeriv (j.val+1) (fun u : ℝ => ψ u t θ) 0
    ∃ C : Fin k → ℝ,

      ∀ (j : Fin k) (θ : S) (t : ℝ), 0≤t →
        ‖F j θ t‖≤C j*Real.sqrt (((1+t)^(d+2))⁻¹) := by
  classical
  intro E μ S h K ψ F
  let J := fun (j : Fin k) (θ : S) (t : ℝ) =>
    iteratedDeriv (j.val+1) (fun u : ℝ => ψ u t θ) 0
  let c := fun j : Fin k => (((j.val+1)! : ℝ)⁻¹)
  obtain ⟨δD,hδD,hDec⟩ := manuscript_actual_finite_polynomial_fourier_claim1 d m hd P he
  choose D hD hBound using hDec
  let C := fun j : Fin k => c j*(D (j.val+1)*Real.sqrt ((2:ℝ)^(d+2)))
  have hDecay (j : Fin k) (θ : S) (t : ℝ) (ht : 0≤t) :
      ‖F j θ t‖≤C j*Real.sqrt (((1+t)^(d+2))⁻¹) := by
    have hh := hBound (j.val+1) 0 (by simpa only [abs_zero] using hδD) θ t
    have hRaw := manuscript_tay_low_high_to_sqrt_envelope
      d (D (j.val+1)) t ‖J j θ t‖ (hD (j.val+1)) ht
      (fun hl => hh.1 (by simpa only [abs_of_nonneg ht] using hl))
      (fun hu => by
        have hHigh := hh.2 (by simpa only [abs_of_nonneg ht] using hu)
        simpa only [abs_of_nonneg ht] using hHigh)
    have hc : 0≤c j := inv_nonneg.mpr (Nat.cast_nonneg _)
    change ‖c j • J j θ t‖≤C j*Real.sqrt (((1+t)^(d+2))⁻¹)
    rw [norm_smul,Real.norm_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left hRaw hc).trans_eq (by dsimp only [C]; ring)
  exact ⟨C,hDecay⟩

end TuranConvex
