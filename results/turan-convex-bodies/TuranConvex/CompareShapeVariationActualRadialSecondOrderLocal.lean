module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.CompareShapeVariationActualMinimizerTrial
import TuranConvex.CompareShapeVariationActualChartQuotient
import TuranConvex.CompareShapeVariationTangentQuadraticMinimum

public section
namespace TuranConvex

theorem compareShapeVariation_actualRadialSecondOrderLocal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ z ∈ K, -z ∈ K) (hInterior : (interior K).Nonempty)
    (θ g : E) (hθ : ‖θ‖ = 1) (hg : inner ℝ θ g = 0)
    (U : E → ℝ) (s L C B M η : ℝ)
    (hs : |s| ≤ 1) (hL : 0 ≤ L) (hC : 4*L ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hMC : M ≤ C) (hSmall : C * |s| ≤ (1:ℝ)/2)
    (hgSize : ‖g‖ ≤ M * |s|) (ha : |U θ| ≤ B * |s|) :
    let H := fun x : E => sSup ((fun u : E => inner ℝ u x) '' K)
    let chart := fun z : E => z + Real.sqrt (1-‖z‖^2) • θ
    (∀ x : E, ‖x‖ = 1 → H x = 1+U x) →
    (1:ℝ)/2 ≤ H θ →
    (∀ v : E, ‖v‖ = 1 → H θ-H v ≤ L * |s| * ‖θ-v‖) →
    (∀ z : E, inner ℝ θ z = 0 → ‖z‖ ≤ C * |s| →
      |U (chart z)-U θ-inner ℝ g z| ≤ η * |s|^2) →
    ∃ ρ : ℝ,
      (∀ r : ℝ, 0 ≤ r → (r • θ ∈ K ↔ r ≤ ρ)) ∧
      |ρ - (1+U θ - ‖g‖^2/2)| ≤
        (2*η+(2*C^2*B+2*M*C^3+3*C^4)* |s|) * |s|^2 := by
  let H := fun x : E => sSup ((fun u : E => inner ℝ u x) '' K)
  let chart := fun z : E => z + Real.sqrt (1-‖z‖^2) • θ
  let Q := fun z : E => H (chart z)/Real.sqrt (1-‖z‖^2)
  let budget := (2*η+(2*C^2*B+2*M*C^3+3*C^4)* |s|) * |s|^2
  change (∀ x : E, ‖x‖ = 1 → H x = 1+U x) →
    (1:ℝ)/2 ≤ H θ →
    (∀ v : E, ‖v‖ = 1 → H θ-H v ≤ L * |s| * ‖θ-v‖) →
    (∀ z : E, inner ℝ θ z = 0 → ‖z‖ ≤ C * |s| →
      |U (chart z)-U θ-inner ℝ g z| ≤ η * |s|^2) →
    ∃ ρ : ℝ, (∀ r : ℝ, 0 ≤ r → (r • θ ∈ K ↔ r ≤ ρ)) ∧
      |ρ - (1+U θ - ‖g‖^2/2)| ≤ budget
  intro hSupport hHalf hLip hTaylor
  have hC0 : 0 ≤ C := hM.trans hMC
  have hgC : ‖g‖ ≤ C * |s| :=
    hgSize.trans (mul_le_mul_of_nonneg_right hMC (abs_nonneg s))
  obtain ⟨z,hzOrth,hzSize,hzUnit,htUnit,hOrder,hRay⟩ :=
    compareShapeVariation_actualRadialMinimizerTrial K hK hc hSym hInterior
      θ g hθ hg L C s hL hC hSmall hgC hHalf hLip
  have hnOrth : inner ℝ θ (-g) = 0 := by rw [inner_neg_right,hg,neg_zero]
  have hnC : ‖-g‖ ≤ C * |s| := by rw [norm_neg]; exact hgC
  have hbudget (w : E) (hwOrth : inner ℝ θ w = 0)
      (hw : ‖w‖ ≤ C * |s|) (hwUnit : ‖chart w‖ = 1) :
      |Q w-(1+U θ+inner ℝ g w+‖w‖^2/2)| ≤ budget := by
    change |H (chart w)/Real.sqrt (1-‖w‖^2) -
      (1+U θ+inner ℝ g w+‖w‖^2/2)| ≤ budget
    rw [hSupport _ hwUnit]
    exact compareShapeVariation_actualChartQuotientBudget U θ w g |s| C B M η
      hθ hwOrth (abs_nonneg _) hs hC0 hB hM hw (hw.trans hSmall)
      hgSize ha (hTaylor w hwOrth hw)
  have hQOrder : Q z ≤ Q (-g) := hOrder
  have hFinal := compareShapeVariation_tangentQuadratic_minimumComparison g z
    (1+U θ) (Q z) (Q (-g)) budget hQOrder
    (hbudget z hzOrth hzSize hzUnit) (hbudget (-g) hnOrth hnC htUnit)
  exact ⟨Q z, hRay, hFinal⟩

end TuranConvex
