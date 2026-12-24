module

public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public section

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

/-- Actual autocorrelation value at zero and global bound from the original
L² density. The arithmetic inequality 2uv≤u²+v² avoids importing Hölder. -/
theorem compareShapeVariation_literalAutocorrelation_l2_bound
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : MemLp f 2 volume) :
    let B := ∫ x, ‖f x‖^2
    compareShapeVariation_literalAutocorrelation f 0 = (B : ℂ) ∧
      ∀ t, ‖compareShapeVariation_literalAutocorrelation f t‖ ≤ B := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := ∫ x : E, ‖f x‖^2
  have hf2 : Integrable (fun x : E => ‖f x‖^2) :=
    MemLp.integrable_norm_pow (p := (2 : ℕ)) hf (by decide)
  change compareShapeVariation_literalAutocorrelation f 0 = (B : ℂ) ∧
    ∀ t, ‖compareShapeVariation_literalAutocorrelation f t‖ ≤ B
  constructor
  · change (∫ x : E, f (x+0) * conj (f x)) = (B : ℂ)
    simp only [add_zero, Complex.mul_conj', ← Complex.ofReal_pow,
      integral_complex_ofReal, B]
  · intro t
    let F := fun x : E => f (x+t) * conj (f x)
    let N := fun x : E => ‖f (x+t)‖^2
    let S := fun x : E => ‖f x‖^2
    let M := fun x : E => (N x + S x)/2
    let T := MeasurableEquiv.addRight t
    have hT : MeasurePreserving T (volume : Measure E) volume :=
      measurePreserving_add_right volume t
    have hN : Integrable N := hT.integrable_comp_of_integrable hf2
    have hM : Integrable M := (hN.add hf2).div_const 2
    have hdom : ∀ x, ‖F x‖ ≤ M x := by
      intro x
      dsimp only [F,M,N,S]
      rw [norm_mul, Complex.norm_conj]
      rw [le_div_iff₀ (zero_lt_two : (0 : ℝ) < 2)]
      calc
        _ = 2 * ‖f (x+t)‖ * ‖f x‖ := by ac_rfl
        _ ≤ _ := two_mul_le_add_sq _ _
    have hFm : AEStronglyMeasurable F :=
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hT.quasiMeasurePreserving).mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    have hF : Integrable F := hM.mono' hFm (Filter.Eventually.of_forall hdom)
    have hmass : (∫ x : E, M x) = B := by
      change (∫ x : E, (N x + S x)/2) = B
      rw [integral_div, integral_add hN hf2]
      have hNmass : (∫ x : E, N x) = B := hT.integral_comp' S
      change ((∫ x : E, N x) + B) / 2 = B
      rw [hNmass, add_self_div_two]
    exact (norm_integral_le_integral_norm F).trans
      ((integral_mono_ae hF.norm hM (Filter.Eventually.of_forall hdom)).trans_eq hmass)

end TuranConvex
