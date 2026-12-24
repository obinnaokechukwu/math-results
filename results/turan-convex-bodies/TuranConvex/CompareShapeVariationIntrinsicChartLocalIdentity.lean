module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.CompareShapeVariationPhysicalTangentChart
import TuranConvex.CompareShapeVariationSphereNormalization

public section

open Filter
open scoped Topology

namespace TuranConvex

theorem compareShapeVariation_normalizedSphere_eventuallyIntrinsicChart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (hx : ‖x‖ = 1)
    (P : E →L[ℝ] LinearMap.ker ((innerSL ℝ x).toLinearMap))
    (hP : ∀ w : E, (P w : E) = w - inner ℝ x w • x) :
    (fun y : E => ‖y‖⁻¹ • y) =ᶠ[𝓝 x]
      (fun y : E =>
        let n : E := ‖y‖⁻¹ • y
        let z : E := P n
        z + Real.sqrt (1-‖z‖^2) • x) := by
  let n : E → E := fun y : E => ‖y‖⁻¹ • y
  have hnx : n x = x := by simp [n, hx]
  obtain ⟨D, hD, _⟩ := compareShapeVariation_unitNormalization_hasFDerivAt x hx
  have hncont : ContinuousAt n x := hD.continuousAt
  have hh : ContinuousAt (fun y : E => inner ℝ x (n y)) x := by
    exact ((innerSL ℝ x).continuous.continuousAt).comp hncont
  have hθθ : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hcos : ∀ᶠ y in 𝓝 x, 0 < inner ℝ x (n y) := by
    have hpos : 0 < inner ℝ x (n x) := by rw [hnx, hθθ]; exact zero_lt_one
    exact hh.eventually_mem (s := Set.Ioi (0 : ℝ)) (lt_mem_nhds hpos)
  have hypos : ∀ᶠ y : E in 𝓝 x, 0 < ‖y‖ := by
    have hc : ContinuousAt (fun y : E => ‖y‖) x := continuous_norm.continuousAt
    have hpos : 0 < ‖x‖ := by rw [hx]; exact zero_lt_one
    exact hc.eventually_mem (s := Set.Ioi (0 : ℝ)) (lt_mem_nhds hpos)
  filter_upwards [hcos, hypos] with y hy hny
  have hun : ‖n y‖ = 1 := by
    change ‖‖y‖⁻¹ • y‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne']
  have eq := (compareShapeVariation_positiveNormal_tangentChart x (n y) hx hun hy).2.2.2.2
  change n y = (P (n y) : E) + Real.sqrt (1-‖(P (n y) : E)‖^2) • x
  rw [hP]
  exact eq

end TuranConvex
