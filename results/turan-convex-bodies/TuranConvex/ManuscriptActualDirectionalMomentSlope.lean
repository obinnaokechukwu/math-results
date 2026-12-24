module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualDirectionalMomentUniformFirstOrder
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace TuranConvex

/-- First derivative of the literal normalized-sphere angular moment,
along a punctured path or a punctured sequence filter. The uniform approach
of the physical radial profiles is used before taking the scalar limit. -/
public theorem manuscript_actual_directional_moment_slope
    (d m n : ℕ) (l : Filter ℝ)
    (hs₀ : Tendsto (fun s : ℝ => s) l (𝓝 (0 : ℝ)))
    (hsne : ∀ᶠ s : ℝ in l, s ≠ 0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    ∀ (H F : ℝ → S → ℝ) (G : S → ℝ), Continuous G →
      ∀ (B : ℝ) (α : ℝ → ℝ), Tendsto α l (𝓝 0) →
      (∀ᶠ s in l, Continuous (H s) ∧
        (∀ θ, H s θ = 1+s*F s θ) ∧ (∀ θ, |F s θ| ≤ B) ∧
        (∀ θ, |F s θ - G θ| ≤ α s) ∧ B*|s| ≤ 1) →
      ∀ v : S,
      let W : S → ℝ := fun θ => (inner ℝ (v : E) (θ : E))^n
      Tendsto (fun s => ((∫ θ, W θ * (H s θ)^m ∂σ) - (∫ θ, W θ ∂σ))/s) l
        (𝓝 ((m : ℝ) * ∫ θ, W θ * G θ ∂σ)) := by
  intro E μ ν σ S H F G hG B α hα hdata v W
  obtain ⟨C,_,hBound⟩ := manuscript_actual_directional_moment_uniform_first_order d m n
  let A : ℝ → ℝ := fun s => ∫ θ : S, W θ * (H s θ)^m ∂σ
  let A₀ : ℝ := ∫ θ : S, W θ ∂σ
  let A₁ : ℝ := (m : ℝ) * ∫ θ : S, W θ * G θ ∂σ
  let err : ℝ → ℝ := fun s => C*B^2*|s|+(m : ℝ)*α s
  have habs : Tendsto (fun s : ℝ => |s|) l (𝓝 0) := by
    have Habs := (continuous_abs.tendsto (0 : ℝ)).comp hs₀
    change Tendsto (fun s : ℝ => |s|) l (𝓝 (|(0 : ℝ)|)) at Habs
    rwa [abs_zero] at Habs
  have hErr : Tendsto err l (𝓝 0) := by
    have h := (Filter.Tendsto.const_mul (C*B^2) habs).add
      (Filter.Tendsto.const_mul (m : ℝ) hα)
    simpa only [err,mul_zero,zero_add] using h
  change Tendsto (fun s => (A s-A₀)/s) l (𝓝 A₁)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hErr
  filter_upwards [hsne,hdata] with s hs hd
  obtain ⟨hHs,he,hb,hαs,hsmall⟩ := hd
  have hE := hBound v (H s) (F s) G hHs hG s B (α s) he hb hαs hsmall
  have hMul : ((m : ℝ)*s)*(∫ θ : S, W θ * G θ ∂σ) = s*A₁ := by
    dsimp only [A₁]
    ac_rfl
  have hB : |A s-A₀-s*A₁| ≤ err s * |s| := by
    change |A s-A₀-((m : ℝ)*s)*(∫ θ : S, W θ * G θ ∂σ)| ≤ err s * |s| at hE
    rw [hMul] at hE
    exact hE
  have hdiv : (A s-A₀)/s - A₁ = (A s-A₀-s*A₁)/s := by
    field_simp [hs]
  rw [Real.norm_eq_abs,hdiv,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hs)).2 hB

end TuranConvex
