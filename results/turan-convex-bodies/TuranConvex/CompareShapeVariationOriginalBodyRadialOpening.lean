module

public import TuranConvex.CompareShapeVariationOriginalRadialMinimum
public import TuranConvex.CompareShapeVariationOriginalSupportRegularity
public import TuranConvex.CompareShapeVariationRadialLocalization

public section

open Set Metric

namespace TuranConvex

/-- The original symmetric body's ray endpoint is attained at a
positive-cosine support normal, which is quantitatively localized by
the stated pointwise small-deformation estimate. -/
theorem compareShapeVariation_originalBodyRadialOpening
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ z ∈ K, -z ∈ K) (hInterior : (interior K).Nonempty)
    (θ : E) (hθ : ‖θ‖ = 1) (L s : ℝ) (hL : 0 ≤ L) :
    let H := fun ω : E => sSup ((fun z : E => inner ℝ z ω) '' K)
    (1/2 : ℝ) ≤ H θ →
    (∀ v : E, ‖v‖ = 1 → H θ - H v ≤ L * |s| * ‖θ-v‖) →
    ∃ ω : E, ‖ω‖ = 1 ∧ 0 < inner ℝ θ ω ∧ ‖θ - ω‖ ≤ 4 * L * |s| ∧
      (∀ v : E, ‖v‖ = 1 → 0 < inner ℝ θ v →
        H ω / inner ℝ θ ω ≤ H v / inner ℝ θ v) ∧
      ∀ r : ℝ, 0 ≤ r → (r • θ ∈ K ↔ r ≤ H ω / inner ℝ θ ω) := by
  let H := fun ω : E => sSup ((fun z : E => inner ℝ z ω) '' K)
  change (1/2 : ℝ) ≤ H θ →
    (∀ v : E, ‖v‖ = 1 → H θ - H v ≤ L * |s| * ‖θ-v‖) →
    ∃ ω : E, ‖ω‖ = 1 ∧ 0 < inner ℝ θ ω ∧ ‖θ - ω‖ ≤ 4 * L * |s| ∧
      (∀ v : E, ‖v‖ = 1 → 0 < inner ℝ θ v →
        H ω / inner ℝ θ ω ≤ H v / inner ℝ θ v) ∧
      ∀ r : ℝ, 0 ≤ r → (r • θ ∈ K ↔ r ≤ H ω / inner ℝ θ ω)
  intro hHalf hLip
  have hne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hInterior
    exact ⟨x, interior_subset hx⟩
  have hReg : Continuous H ∧ ∀ ω : E, ‖ω‖ = 1 → 0 < H ω :=
    compareShapeVariation_originalSupport_continuous_pos K hK hc hSym hInterior
  obtain ⟨ω, hω, hCos, hMin, hRay⟩ :=
    compareShapeVariation_originalRadialQuotient_min K hK hne hc θ hθ
      hReg.1.continuousOn hReg.2
  have hθCos : inner ℝ θ θ = 1 := by
    rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hComp : H ω / inner ℝ θ ω ≤ H θ := by
    have ht := hMin θ hθ (by rw [hθCos]; exact zero_lt_one)
    rw [hθCos, div_one] at ht
    exact ht
  have hLocal : ‖θ - ω‖ ≤ 4 * L * |s| :=
    compareShapeVariation_radialQuotient_localization θ ω hθ hω
      (H θ) (H ω) L s hL hHalf hCos hComp (hLip ω hω)
  exact ⟨ω, hω, hCos, hLocal, hMin, hRay⟩

end TuranConvex
