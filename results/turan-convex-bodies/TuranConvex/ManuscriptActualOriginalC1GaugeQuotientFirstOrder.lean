module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TuranConvex.CompareShapeVariationActualUniformRadialPowerFirstOrder
import TuranConvex.ManuscriptActualOriginalBodyGaugeRadialProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Metric
open scoped Topology

namespace TuranConvex

/-- The authentic gauge of the original C¹ support path has the prescribed
uniform first radial derivative, with the original true ray normalized at 1.
The support-to-radius correspondence is proved, not introduced as a premise. -/
public theorem manuscript_actual_original_C1_gauge_quotient_first_order
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (K : ℝ → Set E) (F : ℝ → E → ℝ) (F₀ : E → ℝ)
    (G : ℝ → E → E) (G₀ : E → E)
    (hK : ∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty)
    (htan : ∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G s x) x = 0)
    (hF : ∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0)
    (hF₀ : ContinuousOn F₀ (sphere (0:E) 1))
    (hG₀ : ContinuousOn G₀ (sphere (0:E) 1))
    (hvconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ sphere (0:E) 1, |F s x-F₀ x| < ε)
    (hgconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ sphere (0:E) 1, ‖G s x-G₀ x‖ < ε)
    (hSupport : ∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) :
    let S := sphere (0:E) 1
    let R := fun (s : ℝ) (θ : S) => (gauge (K s) (θ:E))⁻¹
    ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ : S, |(R s θ-1)/s-F₀ θ.val| ≤ ε := by
  intro S R ε hε
  obtain ⟨δ,hδ,hMain⟩ := compareShapeVariation_actualUniformRadialPowerFirstOrder 1 K F F₀ G G₀
    hK htan hF hF₀ hG₀ hvconv hgconv hSupport ε hε
  refine ⟨δ,hδ,?_⟩
  intro s hs hsδ θ
  have hNorm : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  obtain ⟨hc,hConv,hSym,hI⟩ := hK s hs
  obtain ⟨_,_,_,_,hUniq⟩ := manuscript_actual_original_body_gauge_radial_profile
    (K s) hc hConv hSym hI
  obtain ⟨ρ,hRay,hρ⟩ := hMain s hs hsδ θ.val hNorm
  have hρR : ρ = R s θ := hUniq θ ρ hRay
  have hErr : |R s θ-(1+s*F₀ θ.val)| ≤ ε * |s| := by
    simpa only [hρR,pow_one,Nat.cast_one,one_mul] using hρ
  have hChange : (R s θ-1)/s-F₀ θ.val = (R s θ-(1+s*F₀ θ.val))/s := by
    field_simp [hs]
    ring
  rw [hChange,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hs)).2 hErr

end TuranConvex
