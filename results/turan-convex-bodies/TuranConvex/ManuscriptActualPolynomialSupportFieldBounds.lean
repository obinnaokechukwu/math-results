module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.CompareShapeVariationEuclideanPolynomialContDiff
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open Set Metric

namespace TuranConvex

/-- A fixed genuine even support polynomial supplies the uniform small-path
support field bounds without invoking half-space geometry or Fourier facts. -/
public theorem manuscript_actual_polynomial_support_field_bounds
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ z : Fin d → ℝ, MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let h := fun (s : ℝ) (θ : E) => 1+s*p θ
    (∀ (s : ℝ) (x : E), h s (-x) = h s x) ∧
      ∃ B : ℝ, 0 ≤ B ∧ (∀ θ : S, |p θ.val| ≤ B) ∧
        ∀ (s : ℝ), |s| * B ≤ 1/2 → ∀ θ : S, 1/2 ≤ h s θ.val ∧ h s θ.val ≤ 2 := by
  intro E S p h
  have hEven (θ : E) : p (-θ) = p θ := by
    change MvPolynomial.eval (fun i => -θ.ofLp i) P = MvPolynomial.eval θ.ofLp P
    exact he θ.ofLp
  have hp : Continuous p := (compareShapeVariation_euclideanPolynomial_contDiff d P).continuous
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hp₁ : Continuous (fun θ : S => |p θ.val|) := (hp.comp continuous_subtypeVal).abs
  obtain ⟨B₀,hB₀⟩ := (isCompact_range hp₁).bddAbove
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hV (θ : S) : |p θ.val| ≤ B := (hB₀ ⟨θ,rfl⟩).trans (le_max_left _ _)
  refine ⟨?_,B,hB,hV,?_⟩
  · intro s x
    change 1+s*p (-x) = 1+s*p x
    rw [hEven x]
  · intro s hs θ
    have hsP : |s*p θ.val| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hV θ) (abs_nonneg s)).trans hs
    have hb := abs_le.mp hsP
    change 1/2 ≤ 1+s*p θ.val ∧ 1+s*p θ.val ≤ 2
    constructor <;> linarith only [hb.1,hb.2]

end TuranConvex
