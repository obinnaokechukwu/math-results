module
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Topology

open Set Metric
open scoped Topology

namespace TuranConvex

/-- Radial profile of the original compact full-dimensional symmetric convex body.
The gauge is that of the same K; no radial regularity or measurable selector
is supplied as an additional assumption. -/
public theorem manuscript_actual_original_body_gauge_radial_profile
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hInterior : (interior K).Nonempty) :
    let R : sphere (0 : E) 1 → ℝ := fun θ => (gauge K (θ : E))⁻¹
    (0 : E) ∈ K ∧ Continuous R ∧ (∀ (θ : sphere (0:E) 1), 0 < R θ) ∧
      (∀ (θ : sphere (0:E) 1) (r : ℝ), 0 ≤ r → (r • (θ : E) ∈ K ↔ r ≤ R θ)) ∧
      (∀ (θ : sphere (0:E) 1) (ρ : ℝ), (∀ r : ℝ, 0 ≤ r → (r • (θ : E) ∈ K ↔ r ≤ ρ)) →
        ρ = R θ) := by
  intro R
  obtain ⟨x,hx⟩ := hInterior
  have hmid := hc.combo_interior_self_mem_interior hx
    (hSym x (interior_subset hx)) (a := (1:ℝ)/2) (b := (1:ℝ)/2)
    (half_pos zero_lt_one) (half_pos (show (0:ℝ) < 1 from zero_lt_one)).le (add_halves (1:ℝ))
  have hni : (0:E) ∈ interior K := by
    simpa only [smul_neg, add_neg_cancel] using hmid
  have h0 : (0:E) ∈ K := interior_subset hni
  have hN : K ∈ 𝓝 (0:E) := mem_interior_iff_mem_nhds.mp hni
  have hg (θ : sphere (0:E) 1) : 0 < gauge K (θ:E) := by
    apply (gauge_pos (absorbent_nhds_zero hN) (hK.isVonNBounded ℝ)).2
    intro hz
    have hn : ‖(θ:E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    simp [hz] at hn
  have hR (θ : sphere (0:E) 1) : 0 < R θ := inv_pos.mpr (hg θ)
  have hRC : Continuous R :=
    ((continuous_gauge hc hN).comp continuous_subtypeVal).inv₀
      (fun θ => (hg θ).ne')
  have hRay (θ : sphere (0:E) 1) (r : ℝ) (hr : 0 ≤ r) :
      r • (θ:E) ∈ K ↔ r ≤ R θ := by
    have hmem : gauge K (r • (θ:E)) ≤ 1 ↔ r • (θ:E) ∈ K := by
      rw [gauge_le_one_iff_mem_closure hc hN, hK.isClosed.closure_eq]
    rw [← hmem, gauge_smul_of_nonneg hr, smul_eq_mul]
    change r * gauge K (θ:E) ≤ 1 ↔ r ≤ (gauge K (θ:E))⁻¹
    rw [← one_div]
    exact (le_div_iff₀ (hg θ)).symm
  refine ⟨h0,hRC,hR,hRay,?_⟩
  intro θ ρ hρ
  have hρ0 : 0 ≤ ρ := (hρ 0 le_rfl).1 (by simpa only [zero_smul] using h0)
  have hρK : ρ • (θ:E) ∈ K := (hρ ρ hρ0).2 le_rfl
  have hRK : R θ • (θ:E) ∈ K := (hRay θ _ (hR θ).le).2 le_rfl
  exact le_antisymm ((hRay θ ρ hρ0).1 hρK) ((hρ _ (hR θ).le).1 hRK)

end TuranConvex
