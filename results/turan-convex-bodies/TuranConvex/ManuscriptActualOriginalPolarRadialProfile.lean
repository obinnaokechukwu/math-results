module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
import TuranConvex.CompareShapeVariationOriginalSupportRegularity

open Set Metric

namespace TuranConvex

/-- The actual polar K° = {y : h_K(y) ≤ 1} is compact and has the
continuous positive radial profile 1/h_K on the same Euclidean sphere. -/
public theorem manuscript_actual_original_polar_radial_profile
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [Nontrivial E]
    (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hInterior : (interior K).Nonempty) :
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let P : Set E := {y | H y ≤ 1}
    let R : sphere (0:E) 1 → ℝ := fun θ => (H (θ:E))⁻¹
    IsCompact P ∧ (0:E) ∈ P ∧ Continuous R ∧
      (∀ θ : sphere (0:E) 1, 0 < R θ) ∧
      (∀ (θ : sphere (0:E) 1) (r : ℝ), 0 ≤ r →
        (r • (θ:E) ∈ P ↔ r ≤ R θ)) := by
  intro H P R
  have hne : K.Nonempty := hInterior.mono interior_subset
  have reg : Continuous H ∧ ∀ θ : E, ‖θ‖ = 1 → 0 < H θ :=
    compareShapeVariation_originalSupport_continuous_pos K hK hc hSym hInterior
  have hGreat (y : E) : IsGreatest ((fun z : E => inner ℝ z y) '' K) (H y) := by
    have hct : Continuous (fun z : E => inner ℝ z y) := continuous_id.inner continuous_const
    have hI := hK.image hct
    exact ⟨hI.sSup_mem (hne.image _), fun _ hz => le_csSup hI.bddAbove hz⟩
  have hHom (y : E) (r : ℝ) (hr : 0 ≤ r) : H (r • y) = r * H y := by
    have hct : Continuous (fun z : E => inner ℝ z (r • y)) :=
      continuous_id.inner continuous_const
    apply le_antisymm
    · apply csSup_le (hne.image _)
      rintro _ ⟨z,hz,rfl⟩
      change inner ℝ z (r • y) ≤ r * H y
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left ((hGreat y).2 ⟨z,hz,rfl⟩) hr
    · obtain ⟨z,hz,hzH⟩ := (hGreat y).1
      rw [← hzH, ← real_inner_smul_right]
      exact le_csSup (hK.image hct).bddAbove ⟨z,hz,rfl⟩
  have h0H : H (0:E) = 0 := by simpa only [zero_smul, zero_mul] using hHom (0:E) 0 le_rfl
  have h0 : (0:E) ∈ P := by
    change H 0 ≤ 1
    rw [h0H]
    exact zero_le_one
  have hPc : IsClosed P := isClosed_le reg.1 continuous_const
  have hSphere : (sphere (0:E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn hSphere reg.1.continuousOn
  have hm : 0 < H v := reg.2 v (mem_sphere_zero_iff_norm.mp hv)
  have hPb : P ⊆ closedBall (0:E) (H v)⁻¹ := by
    intro y hy
    by_cases hy0 : y = 0
    · subst y
      exact mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using (inv_pos.mpr hm).le)
    · let u : E := ‖y‖⁻¹ • y
      have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hu : ‖u‖ = 1 := by
        change ‖‖y‖⁻¹ • y‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
      have hYu : ‖y‖ • u = y := by
        change ‖y‖ • (‖y‖⁻¹ • y) = y
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      change H y ≤ 1 at hy
      rw [← hYu, hHom u _ hn.le] at hy
      have hmul := (mul_le_mul_of_nonneg_left (hmin (mem_sphere_zero_iff_norm.mpr hu)) hn.le).trans hy
      exact mem_closedBall_zero_iff.mpr (by
        simpa only [one_div] using (le_div_iff₀ hm).2 hmul)
  have hP : IsCompact P := (isCompact_closedBall (0:E) (H v)⁻¹).of_isClosed_subset hPc hPb
  have hθ (θ : sphere (0:E) 1) : 0 < H (θ:E) :=
    reg.2 _ (mem_sphere_zero_iff_norm.mp θ.property)
  have hR (θ : sphere (0:E) 1) : 0 < R θ := inv_pos.mpr (hθ θ)
  have hRc : Continuous R :=
    (reg.1.comp continuous_subtypeVal).inv₀ (fun θ => (hθ θ).ne')
  refine ⟨hP,h0,hRc,hR,?_⟩
  intro θ r hr
  change H (r • (θ:E)) ≤ 1 ↔ r ≤ (H (θ:E))⁻¹
  rw [hHom _ r hr]
  rw [← one_div]
  exact (le_div_iff₀ (hθ θ)).symm

end TuranConvex
