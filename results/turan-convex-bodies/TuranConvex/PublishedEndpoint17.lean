module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.ManuscriptActualFourfoldOvalAllOrderFlatness
import all TuranConvex.ManuscriptActualComplexAndRealTuranMasses
import all TuranConvex.ManuscriptActualFourfoldOvalPolynomialBody
import all TuranConvex.ManuscriptComplexPDRealPart

public section

namespace TuranPublished
open MeasureTheory Set Metric
open scoped BigOperators
public theorem manuscript_actual_fourfold_oval_all_order_flatness (j : ℕ) :
    let E := EuclideanSpace ℝ (Fin 2)
    let S := sphere (0:E) 1
    let P : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ => manuscriptFourfoldOvalPolynomial
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤
      1+∑ i : Fin 1, s^(i.val+1)*MvPolynomial.eval θ.val.ofLp (P i)}
    ∃ δ C : ℝ, 0<δ ∧ δ≤1/15 ∧ 0≤C ∧
      ∀ s : ℝ, |s|<δ →
        (volume : Measure E).real (K s)=Real.pi*(1-15*s^2/2) ∧
        0≤manuscriptComplexTuranValue (K s)-Real.pi*(1-15*s^2/2) ∧
        manuscriptComplexTuranValue (K s)-Real.pi*(1-15*s^2/2)≤C*|s|^j := by
  exact TuranConvex.manuscript_actual_fourfold_oval_all_order_flatness j
end TuranPublished
