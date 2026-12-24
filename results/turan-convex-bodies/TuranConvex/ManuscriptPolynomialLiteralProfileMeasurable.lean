module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Metric Set
open scoped BigOperators

namespace TuranConvex

/-- The literal polynomial spectral family is jointly measurable in direction
and radial frequency. The physical integral is the actual unit-ball Fourier
density; no selection of line factors or boundary profiles is used. -/
public theorem manuscript_polynomial_literal_profile_joint_measurable
    (d r : ℕ) (e : EuclideanSpace ℝ (Fin (d+1))) (a : ℝ)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Measurable (fun θ => q θ j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0 : E) 1
    Measurable (fun p : S × E => Complex.ofReal a *
      compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) r (q p.1))
        (‖p.2‖ • e)) := by
  intro E S
  let Z := (S × E) × E
  let B := closedBall (0 : E) 1
  let Q := fun p : Z => ∑ j : Fin (r+1), q p.1.1 j * ‖p.2‖^(2*j.val)
  let b := fun p : Z => ‖p.1.2‖ • e
  let c := fun p : Z => inner ℝ p.2 (b p)
  let phase := fun p : Z => Complex.exp ((↑(-c p) : ℂ) * Complex.I)
  let reg := {p : Z | p.2 ∈ B}
  let A := fun p : Z => reg.indicator (fun z => Complex.ofReal (Q z)) p
  let f := fun p : Z => phase p * A p
  have hΘ : Measurable (fun p : Z => p.1.1) := measurable_fst.comp measurable_fst
  have hQ : Measurable Q :=
    Finset.measurable_sum _ fun j _ =>
      ((hq j).comp hΘ).mul ((measurable_snd.norm : Measurable (fun p : Z => ‖p.2‖)).pow_const _)
  have hb : Measurable b :=
    ((measurable_snd.comp measurable_fst).norm :
      Measurable (fun p : Z => ‖p.1.2‖)).smul measurable_const
  have hc : Measurable c :=
    (continuous_inner (𝕜 := ℝ)).measurable.comp (measurable_snd.prodMk hb)
  have hp : Measurable phase :=
    Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hc.neg).mul
      measurable_const)
  have hReg : MeasurableSet reg := measurable_snd measurableSet_closedBall
  have hA : Measurable A := (Complex.continuous_ofReal.measurable.comp hQ).indicator hReg
  have hI : Measurable (fun p : S × E => ∫ x : E, f (p,x)) :=
    (hp.mul hA).stronglyMeasurable.integral_prod_right'.measurable
  have hId (p : S × E) :
      compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) r (q p.1))
        (‖p.2‖ • e) = ∫ x : E, f (p,x) := by
    unfold compareShapeVariation_manuscriptLiteralFourier
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change phase (p,x) * B.indicator (fun y => Complex.ofReal (manuscriptBallPolynomial (q p.1) y)) x =
      phase (p,x) * A (p,x)
    by_cases hx : x ∈ B
    · have hx' : (p,x) ∈ reg := hx
      simp only [A,indicator_of_mem hx,indicator_of_mem hx',manuscriptBallPolynomial,Q]
    · have hx' : (p,x) ∉ reg := hx
      simp only [A,indicator_of_notMem hx,indicator_of_notMem hx']
  simp_rw [hId]
  exact measurable_const.mul hI

end TuranConvex
