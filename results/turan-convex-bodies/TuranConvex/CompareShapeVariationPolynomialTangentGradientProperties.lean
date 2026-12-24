module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.Bilinear

public section
namespace TuranConvex

/-- The exact projected gradient used in the derivative comparison is
continuous and tangent on the physical unit sphere. -/
theorem compareShapeVariation_polynomialTangentGradient_properties
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let G := compareShapeVariation_polynomialTangentGradient d P
    Continuous G ∧ ∀ x : E, ‖x‖ = 1 → inner ℝ (G x) x = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let p : E → ℝ := fun x => MvPolynomial.eval x.ofLp P
  let g₀ (x : E) : E :=
    WithLp.toLp 2 (fun k => (fderiv ℝ p x) (EuclideanSpace.single k 1))
  let G := compareShapeVariation_polynomialTangentGradient d P
  have hp : ContDiff ℝ 1 p := compareShapeVariation_euclideanPolynomial_contDiff d P
  have hf : Continuous (fderiv ℝ p) := hp.continuous_fderiv (by decide)
  have hg : Continuous g₀ := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    apply continuous_pi
    intro k
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1:ℝ))).continuous.comp hf
  have hc : Continuous (fun x : E => inner ℝ (g₀ x) x) := hg.inner continuous_id
  refine ⟨?_, ?_⟩
  · change Continuous (fun x : E => g₀ x - inner ℝ (g₀ x) x • x)
    exact hg.sub (hc.smul continuous_id)
  · intro x hx
    change inner ℝ (g₀ x - inner ℝ (g₀ x) x • x) x = 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one, sub_self]

end TuranConvex
