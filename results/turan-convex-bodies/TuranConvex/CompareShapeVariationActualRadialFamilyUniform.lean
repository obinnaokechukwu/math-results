module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TuranConvex.CompareShapeVariationUniformSupportValues
import TuranConvex.CompareShapeVariationUniformGradientFamily
import TuranConvex.CompareShapeVariationChartUniformResidual
import TuranConvex.CompareShapeVariationSupportChordalIntrinsic
import TuranConvex.CompareShapeVariationActualRadialSecondOrderLocal

public section
namespace TuranConvex

theorem compareShapeVariation_actualRadialFamilyUniform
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
    (hF₀ : ContinuousOn F₀ (Metric.sphere (0:E) 1))
    (hG₀ : ContinuousOn G₀ (Metric.sphere (0:E) 1))
    (hvconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ Metric.sphere (0:E) 1, |F s x-F₀ x| < ε)
    (hgconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ Metric.sphere (0:E) 1, ‖G s x-G₀ x‖ < ε)
    (hSupport : ∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) :
    ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ : E, ‖θ‖ = 1 → ∃ ρ : ℝ,
        (∀ r : ℝ, 0 ≤ r → (r • θ ∈ K s ↔ r ≤ ρ)) ∧
        |ρ - (1+s*F s θ-‖s • G s θ‖^2/2)| ≤ ε*s^2 := by
  obtain ⟨B,hB,b,hb,hbAll⟩ :=
    compareShapeVariation_uniformSupportValueBound F F₀ hF₀ hvconv
  obtain ⟨M,hM,hMAll⟩ :=
    compareShapeVariation_uniformSphereGradientFamily G G₀ 0 le_rfl hG₀ hgconv
  obtain ⟨m,hm,hmAll⟩ := hMAll 1 zero_lt_one
  let L := max (2*B) (2*M)
  let C := max (4*L) M
  let A := 2*C^2*B+2*M*C^3+3*C^4
  let U : ℝ → E → ℝ := fun s x => s*F s x
  have hLC : 4*L ≤ C := le_max_left _ _
  have hMC : M ≤ C := le_max_right _ _
  have hC : 0 ≤ C := hM.trans hMC
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  intro ε hε
  let η := ε/4
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨t,ht,htAll⟩ := compareShapeVariation_intrinsicChartUniformResidual U F G G₀ C hC
    (fun _ _ _ _ => rfl) htan hF hG₀ hgconv η hη
  let dB : ℝ := (1/2)/(B+1)
  let dC : ℝ := (1/2)/(C+1)
  let dA : ℝ := (ε/2)/(A+1)
  have hdB : 0 < dB := by dsimp only [dB]; positivity
  have hdC : 0 < dC := by dsimp only [dC]; positivity
  have hdA : 0 < dA := by dsimp only [dA]; positivity
  let d := min b (min m (min t (min 1 (min dB (min dC dA)))))
  have hd : 0 < d := lt_min hb (lt_min hm (lt_min ht (lt_min zero_lt_one
    (lt_min hdB (lt_min hdC hdA)))))
  refine ⟨d,hd,?_⟩
  intro s hs hsd θ hθ
  have hsb := hsd.trans_le (min_le_left _ _)
  have hsmix := hsd.trans_le (min_le_right _ _)
  have hsm := hsmix.trans_le (min_le_left _ _)
  have hstail := hsmix.trans_le (min_le_right _ _)
  have hst := hstail.trans_le (min_le_left _ _)
  have hsrest := hstail.trans_le (min_le_right _ _)
  have hs1 : |s| ≤ 1 := (hsrest.trans_le (min_le_left _ _)).le
  have hsBmix := hsrest.trans_le (min_le_right _ _)
  have hsB := hsBmix.trans_le (min_le_left _ _)
  have hsCmix := hsBmix.trans_le (min_le_right _ _)
  have hsC := hsCmix.trans_le (min_le_left _ _)
  have hsA := hsCmix.trans_le (min_le_right _ _)
  have hsize (D a : ℝ) (hD : 0 ≤ D) (hh : |s| < a/(D+1)) : D * |s| ≤ a := by
    have hh' := (lt_div_iff₀ (show 0 < D+1 by positivity)).mp hh
    nlinarith only [hh', abs_nonneg s]
  have hsphere (x : E) (hx : ‖x‖=1) : x ∈ Metric.sphere (0:E) 1 := by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hx
  have hval (x : E) (hx : ‖x‖=1) : |F s x| ≤ B := hbAll s hs hsb x (hsphere x hx)
  have hgrad (x : E) (hx : ‖x‖=1) : ‖G s x‖ ≤ M :=
    (hmAll s hs hsm).1 x (hsphere x hx)
  have hch := compareShapeVariation_actualSupportIntrinsicChordal (K s) (F s) (G s)
    s B M hB (hsize B (1/2) hB hsB) hval hgrad (htan s hs) (hF s hs) (hSupport s hs)
  have hgθ : inner ℝ θ (s • G s θ) = 0 := by
    have hswap : inner ℝ θ (G s θ) = inner ℝ (G s θ) θ :=
      real_inner_comm (G s θ) θ
    have hzero := hswap.trans (htan s hs θ hθ)
    rw [real_inner_smul_right, hzero, mul_zero]
  have hgSize : ‖s • G s θ‖ ≤ M * |s| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hgrad θ hθ) (abs_nonneg _)
  have hvalSize : |U s θ| ≤ B * |s| := by
    change |s*F s θ| ≤ B * |s|
    rw [abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hval θ hθ) (abs_nonneg _)
  obtain ⟨hcK,hconvK,hsym,hin⟩ := hK s hs
  obtain ⟨ρ,hρ,her⟩ := compareShapeVariation_actualRadialSecondOrderLocal
    (K s) hcK hconvK hsym hin θ (s • G s θ) hθ hgθ (U s) s L C B M η
    hs1 hch.1 hLC hM hB hMC (hsize C (1/2) hC hsC) hgSize hvalSize
    (hSupport s hs) (hch.2 θ hθ).1 (hch.2 θ hθ).2
    (fun z horth hz => by
      rw [sq_abs]
      exact htAll s hs hst θ z hθ horth hz)
  refine ⟨ρ,hρ,?_⟩
  change |ρ - (1+U s θ-‖s • G s θ‖^2/2)| ≤ ε*s^2
  have hFinal : 2*η+A * |s| ≤ ε := by
    have hh := hsize A (ε/2) hA hsA
    dsimp only [η]
    linarith only [hh]
  change |ρ - (1+U s θ-‖s • G s θ‖^2/2)| ≤ (2*η+A * |s|) * |s| ^ 2 at her
  rw [sq_abs] at her
  exact her.trans (mul_le_mul_of_nonneg_right hFinal (sq_nonneg s))

end TuranConvex
