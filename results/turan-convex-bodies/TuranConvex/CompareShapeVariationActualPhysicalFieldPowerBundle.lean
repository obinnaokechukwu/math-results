module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Tactic.Linarith
import TuranConvex.CompareShapeVariationActualUniformPowerFamily
import TuranConvex.CompareShapeVariationUniformSupportValues
import TuranConvex.CompareShapeVariationUniformGradientFamily
import TuranConvex.CompareShapeVariationOriginalSupportRegularity
public section
open Set Metric
namespace TuranConvex
theorem compareShapeVariation_actualPhysicalFieldPowerBundle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [FiniteDimensional ℝ E]
    (K : ℝ → Set E) (F : ℝ → E → ℝ) (F₀ : E → ℝ)
    (G : ℝ → E → E) (G₀ : E → E)
    (hK : ∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty)
    (htan : ∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G s x) x = 0)
    (hF : ∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0)
    (hF₀ : ContinuousOn F₀ (Metric.sphere (0:E) 1))
    (hG₀ : ContinuousOn G₀ (Metric.sphere (0:E) 1))
    (hvconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ Metric.sphere (0:E) 1, |F s x-F₀ x| < ε)
    (hgconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ Metric.sphere (0:E) 1, ‖G s x-G₀ x‖ < ε)
    (hSupport : ∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x)
    (hGcontinuous : ∀ s : ℝ, s ≠ 0 → ContinuousOn (G s) (sphere (0:E) 1)) :
    let d := (Module.finrank ℝ E : ℝ)
    let U (s : ℝ) (θ : sphere (0:E) 1) :=
      sSup ((fun z : E => inner ℝ z (θ:E)) '' K s)-1
    let g (s : ℝ) (θ : sphere (0:E) 1) := s • G s (θ:E)
    ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      (0:E) ∈ K s ∧ Continuous (U s) ∧ Continuous (g s) ∧
      (∃ B M : ℝ, (∀ θ, |U s θ| ≤ B) ∧ (∀ θ, ‖g s θ‖ ≤ M)) ∧
      ∀ θ : sphere (0:E) 1, ∃ ρ : ℝ,
        (∀ r : ℝ, 0 ≤ r → (r • (θ:E) ∈ K s ↔ r ≤ ρ)) ∧
        |ρ^(Module.finrank ℝ E) -
          (1+d*U s θ+(d*(d-1)/2)*(U s θ)^2-(d/2)*‖g s θ‖^2)| ≤ ε*s^2 := by
  let d := (Module.finrank ℝ E : ℝ)
  let U (s : ℝ) (θ : sphere (0:E) 1) :=
    sSup ((fun z : E => inner ℝ z (θ:E)) '' K s)-1
  let g (s : ℝ) (θ : sphere (0:E) 1) := s • G s (θ:E)
  change ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      (0:E) ∈ K s ∧ Continuous (U s) ∧ Continuous (g s) ∧
      (∃ B M : ℝ, (∀ θ, |U s θ| ≤ B) ∧ (∀ θ, ‖g s θ‖ ≤ M)) ∧
      ∀ θ : sphere (0:E) 1, ∃ ρ : ℝ,
        (∀ r : ℝ, 0 ≤ r → (r • (θ:E) ∈ K s ↔ r ≤ ρ)) ∧
        |ρ^(Module.finrank ℝ E) -
          (1+d*U s θ+(d*(d-1)/2)*(U s θ)^2-(d/2)*‖g s θ‖^2)| ≤ ε*s^2
  obtain ⟨B,_,δB,hδB,hUB⟩ :=
    compareShapeVariation_uniformSupportValueBound F F₀ hF₀ hvconv
  obtain ⟨M,_,hM⟩ := compareShapeVariation_uniformSphereGradientFamily G G₀ 0 le_rfl hG₀ hgconv
  obtain ⟨δM,hδM,hGM⟩ := hM 1 zero_lt_one
  intro ε hε
  obtain ⟨δP,hδP,hP⟩ := compareShapeVariation_actualUniformPowerFamily
    (Module.finrank ℝ E) K F F₀ G G₀ hK htan hF hF₀ hG₀ hvconv hgconv hSupport ε hε
  refine ⟨min δB (min δM δP),lt_min hδB (lt_min hδM hδP),?_⟩
  intro s hs hsmall
  have sB := hsmall.trans_le (min_le_left _ _)
  have sM := (hsmall.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have sP := (hsmall.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨hcomp,hconv,hsym,hin⟩ := hK s hs
  obtain ⟨x,hxi⟩ := hin
  have hx : x ∈ K s := interior_subset hxi
  have hzero : (0:E) ∈ K s := by
    simpa only [midpoint_self_neg] using hconv.midpoint_mem hx (hsym x hx)
  have hnorm (θ : sphere (0:E) 1) : ‖(θ:E)‖ = 1 := by
    simpa only [mem_sphere,dist_eq_norm,sub_zero] using θ.property
  have hUeq (θ : sphere (0:E) 1) : U s θ = s*F s (θ:E) := by
    change sSup ((fun z : E => inner ℝ z (θ:E)) '' K s)-1 = _
    rw [hSupport s hs (θ:E) (hnorm θ)]
    linarith
  have hC := (compareShapeVariation_originalSupport_continuous_pos
    (K s) hcomp hconv hsym ⟨x,hxi⟩).1
  have hUcont : Continuous (U s) :=
    (hC.comp continuous_subtypeVal).sub continuous_const
  have hgbase : Continuous (fun θ : sphere (0:E) 1 => G s (θ:E)) :=
    continuousOn_iff_continuous_domRestrict.mp (hGcontinuous s hs)
  have hgcont : Continuous (g s) := continuous_const.smul hgbase
  have huBound (θ : sphere (0:E) 1) : |U s θ| ≤ B * |s| := by
    rw [hUeq,abs_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hUB s hs sB (θ:E) θ.property) (abs_nonneg _)
  have hgBound (θ : sphere (0:E) 1) : ‖g s θ‖ ≤ M * |s| := by
    change ‖s • G s (θ:E)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,mul_comm M]
    exact mul_le_mul_of_nonneg_left ((hGM s hs sM).1 (θ:E) θ.property) (abs_nonneg _)
  refine ⟨hzero,hUcont,hgcont,⟨B * |s|,M * |s|,huBound,hgBound⟩,?_⟩
  intro θ
  obtain ⟨ρ,hRay,herr⟩ := hP s hs sP (θ:E) (hnorm θ)
  refine ⟨ρ,hRay,?_⟩
  have hcoef : (d/2) * ‖g s θ‖^2 = d * ‖s • G s (θ:E)‖^2 / 2 := by
    change (d/2) * ‖s • G s (θ:E)‖^2 = d * ‖s • G s (θ:E)‖^2 / 2
    simp only [div_eq_mul_inv]
    exact mul_right_comm d ((2:ℝ)⁻¹) (‖s • G s (θ:E)‖^2)
  rw [hUeq, hcoef]
  exact herr
end TuranConvex
