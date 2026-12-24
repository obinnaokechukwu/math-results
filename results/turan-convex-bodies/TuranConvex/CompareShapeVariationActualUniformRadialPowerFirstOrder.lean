module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationActualUniformPowerFamily
import TuranConvex.CompareShapeVariationUniformSupportValues
import TuranConvex.CompareShapeVariationUniformGradientFamily
import TuranConvex.CompareShapeVariationRadialPowerFirstOrderResidual

public section
namespace TuranConvex

theorem compareShapeVariation_actualUniformRadialPowerFirstOrder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (d : ℕ) (K : ℝ → Set E) (F : ℝ → E → ℝ) (F₀ : E → ℝ)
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
        |ρ^d - (1+(d:ℝ)*(s*F₀ θ))| ≤ ε * |s| := by
  obtain ⟨B,hB,b,hb,hBAll⟩ := compareShapeVariation_uniformSupportValueBound F F₀ hF₀ hvconv
  obtain ⟨M,hM,hMAll⟩ := compareShapeVariation_uniformSphereGradientFamily G G₀ 0 le_rfl hG₀ hgconv
  obtain ⟨m,hm,hMAt⟩ := hMAll 1 zero_lt_one
  obtain ⟨p,hp,hPow⟩ := compareShapeVariation_actualUniformPowerFamily d K F F₀ G G₀
    hK htan hF hF₀ hG₀ hvconv hgconv hSupport 1 zero_lt_one
  let N : ℝ := d
  let C : ℝ := 1+|N*(N-1)/2| * B^2+N/2*M^2
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hC : 0 ≤ C :=
    add_nonneg (add_nonneg zero_le_one (mul_nonneg (abs_nonneg _) (sq_nonneg _)))
      (mul_nonneg (div_nonneg hN (zero_le_two : (0:ℝ) ≤ 2)) (sq_nonneg _))
  have hN1 : 0 < N+1 := add_pos_of_nonneg_of_pos hN zero_lt_one
  have hC1 : 0 < C+1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  intro ε hε
  let α := (ε/2)/(N+1)
  let cap := (ε/2)/(C+1)
  have hε2 : 0 < ε/2 := half_pos hε
  have hα : 0 < α := div_pos hε2 hN1
  have hcap : 0 < cap := div_pos hε2 hC1
  have hαmul : N*α ≤ ε/2 := by
    calc
      _ = α*N := mul_comm _ _
      _ ≤ α*(N+1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hα.le
      _ = _ := div_mul_cancel₀ _ hN1.ne'
  obtain ⟨a,ha,hClose⟩ := hvconv α hα
  refine ⟨min a (min b (min m (min p cap))), lt_min ha (lt_min hb (lt_min hm (lt_min hp hcap))),?_⟩
  intro s hs hsSmall θ hθ
  have hsA := hsSmall.trans_le (min_le_left _ _)
  have hsTail := hsSmall.trans_le (min_le_right _ _)
  have hsB := hsTail.trans_le (min_le_left _ _)
  have hsTail' := hsTail.trans_le (min_le_right _ _)
  have hsM := hsTail'.trans_le (min_le_left _ _)
  have hsTail'' := hsTail'.trans_le (min_le_right _ _)
  have hsP := hsTail''.trans_le (min_le_left _ _)
  have hsCap := hsTail''.trans_le (min_le_right _ _)
  have hSphere : θ ∈ Metric.sphere (0:E) 1 := by
    simpa only [Metric.mem_sphere,dist_eq_norm,sub_zero] using hθ
  obtain ⟨ρ,hRay,hPowAt⟩ := hPow s hs hsP θ hθ
  refine ⟨ρ,hRay,?_⟩
  have hPhysical : |ρ^d - (1+(d:ℝ)*(s*F s θ) +
      ((d:ℝ)*((d:ℝ)-1)/2)*(s*F s θ)^2 - (d:ℝ)*(|s| * ‖G s θ‖)^2/2)| ≤ s^2 := by
    simpa only [norm_smul,Real.norm_eq_abs,one_mul] using hPowAt
  have hErr := compareShapeVariation_radialPowerFirstOrderResidual
    d (ρ^d) s (F s θ) (F₀ θ) ‖G s θ‖ B M α (hBAll s hs hsB θ hSphere)
    (norm_nonneg _) ((hMAt s hs hsM).1 θ hSphere)
    (hClose s hs hsA θ hSphere).le hPhysical
  have hτ : 0 ≤ |s| := abs_nonneg _
  have hsMul : |s| * (C+1) < ε/2 := (lt_div_iff₀ hC1).mp hsCap
  have hCmul : C * |s| ≤ ε/2 := by
    calc
      _ = |s| * C := mul_comm _ _
      _ ≤ |s| * (C+1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hτ
      _ ≤ _ := hsMul.le
  calc
    _ ≤ C * |s|^2 + (N*α) * |s| := hErr
    _ = (C * |s| + N*α) * |s| := by ring
    _ ≤ (ε/2+ε/2) * |s| :=
      mul_le_mul_of_nonneg_right (add_le_add hCmul hαmul) hτ
    _ = _ := by ring

end TuranConvex
