module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TuranConvex.ManuscriptActualOriginalC1GaugeQuotientFirstOrder
import TuranConvex.ManuscriptActualOriginalBodyGaugeRadialProfile
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Metric Filter
open scoped Topology

namespace TuranConvex

/-- Actual original C¹ body: the capped-at-zero reciprocal gauge and the
same support chart have their true pointwise derivatives and admit common
finite quotient bounds. The only patch is the authentic limiting value 1 at
parameter zero; nonzero parameters retain the exact same body. -/
public theorem manuscript_actual_original_C1_fourier_geometry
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
    let R := fun (s : ℝ) (θ : S) => if s = 0 then 1 else (gauge (K s) (θ:E))⁻¹
    let H := fun (s : ℝ) (θ : S) => 1+s*F s θ.val
    let A := fun (s : ℝ) (θ : S) => (R s θ-1)/s
    (∀ θ : S, R 0 θ = 1 ∧ H 0 θ = 1 ∧
      HasDerivAt (fun s => R s θ) (F₀ θ.val) 0 ∧
      HasDerivAt (fun s => H s θ) (F₀ θ.val) 0) ∧
    ∃ B > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      Continuous (R s) ∧ (∀ θ : S, R s θ = 1+s*A s θ) ∧
      (∀ θ : S, |A s θ| ≤ B ∧ |F s θ.val| ≤ B) ∧ B*|s| ≤ 1/2 := by
  intro S R H A
  have hAQ := manuscript_actual_original_C1_gauge_quotient_first_order
    K F F₀ G G₀ hK htan hF hF₀ hG₀ hvconv hgconv hSupport
  have hR0 (θ : S) : R 0 θ = 1 := by simp [R]
  have hH0 (θ : S) : H 0 θ = 1 := by simp [H]
  have hRs (s : ℝ) (hs : s ≠ 0) (θ : S) :
      R s θ = (gauge (K s) (θ:E))⁻¹ := ite_eq_right hs
  have hAConv (θ : S) : Tendsto (fun s : ℝ => A s θ) (𝓝[≠] 0) (𝓝 (F₀ θ.val)) := by
    apply Metric.tendsto_nhdsWithin_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hQ⟩ := hAQ (ε/2) (half_pos hε)
    refine ⟨δ,hδ,?_⟩
    intro s hs hsδ
    have hsne : s ≠ 0 := hs
    rw [Real.dist_eq, sub_zero] at hsδ
    rw [Real.dist_eq]
    change |(R s θ-1)/s-F₀ θ.val| < ε
    rw [hRs s hsne]
    exact (hQ s hsne hsδ θ).trans_lt (half_lt_self hε)
  have hFConv (θ : S) : Tendsto (fun s : ℝ => F s θ.val) (𝓝[≠] 0) (𝓝 (F₀ θ.val)) := by
    apply Metric.tendsto_nhdsWithin_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hQ⟩ := hvconv ε hε
    refine ⟨δ,hδ,?_⟩
    intro s hs hsδ
    rw [Real.dist_eq, sub_zero] at hsδ
    rw [Real.dist_eq]
    exact hQ s hs hsδ θ.val θ.property
  refine ⟨?_,?_⟩
  · intro θ
    refine ⟨hR0 θ,hH0 θ,?_ ,?_⟩
    · apply hasDerivAt_iff_tendsto_slope_zero.2
      simpa only [A,zero_add,hR0 θ,smul_eq_mul,div_eq_mul_inv,mul_comm] using hAConv θ
    · apply hasDerivAt_iff_tendsto_slope_zero.2
      have he : (fun s : ℝ => s⁻¹ • (H (0+s) θ-H 0 θ)) =ᶠ[𝓝[≠] 0] fun s => F s θ.val := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hsne : s ≠ 0 := hs
        rw [zero_add,hH0]
        change s⁻¹*(1+s*F s θ.val-1) = F s θ.val
        field_simp [hsne]
        ring
      exact (hFConv θ).congr' he.symm
  · let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
    have hCont : Continuous (fun θ : S => |F₀ θ.val|) := hF₀.domRestrict.abs
    obtain ⟨C,hC⟩ := (isCompact_range hCont).bddAbove
    let B := max 0 C + 1
    have hB : 0 < B := add_pos_of_nonneg_of_pos (le_max_left 0 C) zero_lt_one
    have hF₀B (θ : S) : |F₀ θ.val| ≤ max 0 C :=
      (hC ⟨θ,rfl⟩).trans (le_max_right 0 C)
    obtain ⟨δA,hδA,hQA⟩ := hAQ 1 zero_lt_one
    obtain ⟨δF,hδF,hQF⟩ := hvconv 1 zero_lt_one
    have hδB : 0 < 1/(2*B) := one_div_pos.mpr (mul_pos (by norm_num) hB)
    let δ := min δA (min δF (1/(2*B)))
    have hδ : 0 < δ := lt_min hδA (lt_min hδF hδB)
    refine ⟨B,hB,δ,hδ,?_⟩
    intro s hs hsδ
    have hsA := hsδ.trans_le (min_le_left _ _)
    have hsF := hsδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsB := hsδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hc,hConv,hSym,hI⟩ := hK s hs
    obtain ⟨_,hRc,_,_,_⟩ := manuscript_actual_original_body_gauge_radial_profile
      (K s) hc hConv hSym hI
    have hh : R s = fun θ : S => (gauge (K s) (θ:E))⁻¹ := funext (hRs s hs)
    refine ⟨hh.symm ▸ hRc,?_,?_,?_⟩
    · intro θ
      change R s θ = 1+s*((R s θ-1)/s)
      field_simp [hs]
      ring
    · intro θ
      have h₁ := hQA s hs hsA θ
      have h₂ := hQF s hs hsF θ.val θ.property
      have hA : |A s θ-F₀ θ.val| ≤ 1 := by
        simpa only [A,hRs s hs] using h₁
      constructor
      · calc
          |A s θ| ≤ |A s θ-F₀ θ.val|+|F₀ θ.val| := by simpa only [sub_zero] using abs_sub_le (A s θ) (F₀ θ.val) 0
          _ ≤ B := by dsimp only [B]; linarith only [hA,hF₀B θ]
      · calc
          |F s θ.val| ≤ |F s θ.val-F₀ θ.val|+|F₀ θ.val| := by
            simpa only [sub_zero] using abs_sub_le (F s θ.val) (F₀ θ.val) 0
          _ ≤ B := by dsimp only [B]; linarith only [h₂,hF₀B θ]
    · have hr := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hB)).1 hsB
      have heq : |s| * (2*B) = 2 * (B * |s|) := by ring
      rw [heq] at hr
      linarith only [hr]

end TuranConvex
