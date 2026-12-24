module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationActualRadialFamilyUniform
import TuranConvex.CompareShapeVariationActualRadialPowerExpansion
import TuranConvex.CompareShapeVariationUniformSupportValues
import TuranConvex.CompareShapeVariationUniformGradientFamily

public section
namespace TuranConvex

theorem compareShapeVariation_actualUniformPowerFamily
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
        |ρ^d - (1+(d:ℝ)*(s*F s θ)+((d:ℝ)*((d:ℝ)-1)/2)*(s*F s θ)^2 -
          (d:ℝ)*‖s • G s θ‖^2/2)| ≤ ε*s^2 := by
  obtain ⟨B,hB,b,hb,hbAll⟩ :=
    compareShapeVariation_uniformSupportValueBound F F₀ hF₀ hvconv
  obtain ⟨M,hM,hMAll⟩ :=
    compareShapeVariation_uniformSphereGradientFamily G G₀ 0 le_rfl hG₀ hgconv
  obtain ⟨m,hm,hmAll⟩ := hMAll 1 zero_lt_one
  obtain ⟨A,hA,hpower⟩ := compareShapeVariation_actualRadialPowerExpansion d
  let D := M^2/2+1
  let X := B+D
  let J := A*X^3+|((d:ℝ)*((d:ℝ)-1)/2)| * D*(X+B)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hX : 0 ≤ X := add_nonneg hB hD
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
  intro ε hε
  let q := ε/(2*((d:ℝ)+1))
  let η := min 1 q
  have hden : 0 < 2*((d:ℝ)+1) := by positivity
  have hq : 0 < q := div_pos hε hden
  have hη : 0 < η := lt_min zero_lt_one hq
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηd : (d:ℝ)*η ≤ ε/2 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) q) hd
    have he : q*(2*((d:ℝ)+1)) = ε := div_mul_cancel₀ _ hden.ne'
    change (d:ℝ)*η ≤ ε/2
    change (d:ℝ)*η ≤ (d:ℝ)*q at hh
    nlinarith only [hh,he,hq.le]
  obtain ⟨t,ht,hrad⟩ := compareShapeVariation_actualRadialFamilyUniform K F F₀ G G₀
    hK htan hF hF₀ hG₀ hvconv hgconv hSupport η hη
  let p : ℝ := 1/(X+1)
  let q' : ℝ := (ε/2)/(J+1)
  have hp : 0 < p := by dsimp only [p]; positivity
  have hq' : 0 < q' := by dsimp only [q']; positivity
  refine ⟨min b (min m (min t (min 1 (min p q')))),
    lt_min hb (lt_min hm (lt_min ht (lt_min zero_lt_one (lt_min hp hq')))), ?_⟩
  intro s hs hsmall θ hθ
  have hsb := hsmall.trans_le (min_le_left _ _)
  have hsTail := hsmall.trans_le (min_le_right _ _)
  have hsm := hsTail.trans_le (min_le_left _ _)
  have hsTail' := hsTail.trans_le (min_le_right _ _)
  have hst := hsTail'.trans_le (min_le_left _ _)
  have hsRest := hsTail'.trans_le (min_le_right _ _)
  have hs1 := (hsRest.trans_le (min_le_left _ _)).le
  have hsPQ := hsRest.trans_le (min_le_right _ _)
  have hsX := hsPQ.trans_le (min_le_left _ _)
  have hsJ := hsPQ.trans_le (min_le_right _ _)
  obtain ⟨ρ,hRay,hErr⟩ := hrad s hs hst θ hθ
  refine ⟨ρ,hRay,?_⟩
  let τ := |s|
  let u := s * F s θ
  let x := ρ-1
  let gSq := ‖s • G s θ‖^2
  let e := ρ-(1+u-gSq/2)
  have hτ : 0 ≤ τ := abs_nonneg s
  have hsphere : θ ∈ Metric.sphere (0:E) 1 := by
    simpa only [Metric.mem_sphere,dist_eq_norm,sub_zero] using hθ
  have hu : |u| ≤ B*τ := by
    change |s * F s θ| ≤ B*τ
    rw [abs_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hbAll s hs hsb θ hsphere) hτ
  have hg : ‖s • G s θ‖ ≤ M*τ := by
    rw [norm_smul,Real.norm_eq_abs,mul_comm M]
    exact mul_le_mul_of_nonneg_left ((hmAll s hs hsm).1 θ hsphere) hτ
  have hgSq : gSq ≤ M^2*τ^2 := by
    simpa only [gSq,mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM hτ)).mpr hg
  have hgs0 : 0 ≤ gSq := sq_nonneg _
  have he : |e| ≤ η*τ^2 := by simpa only [e,u,gSq,τ,sq_abs] using hErr
  have hdiff : |x-u| ≤ D*τ^2 := by
    have hh : x-u = -(gSq/2)+e := by dsimp only [x,e]; ring
    rw [hh]
    have hab := abs_add_le (-(gSq/2)) e
    rw [abs_neg,abs_of_nonneg (div_nonneg hgs0 (by norm_num))] at hab
    have he1 := he.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hη1 (sq_nonneg τ))
    dsimp only [D]
    nlinarith only [hab,he1,hgSq]
  have hx : |x| ≤ X*τ := by
    have hh := abs_add_le (x-u) u
    rw [sub_add_cancel] at hh
    have hsq : τ^2 ≤ τ := by nlinarith only [mul_nonneg hτ (sub_nonneg.mpr hs1)]
    have hh' := hdiff.trans (mul_le_mul_of_nonneg_left hsq hD)
    dsimp only [X]
    nlinarith only [hh,hh',hu]
  have hx1 : |x| ≤ 1 := by
    have h := (lt_div_iff₀ (show 0 < X+1 by positivity)).mp hsX
    nlinarith only [hx,h,hτ]
  have hJsmall : J*τ ≤ ε/2 := by
    have h := (lt_div_iff₀ (show 0 < J+1 by positivity)).mp hsJ
    nlinarith only [h,hτ]
  have hxEq : x = u-gSq/2+e := by dsimp only [x,e]; ring
  have Hb := hpower x u gSq e τ X B D η hτ hX hB hD hx1 hx hu hdiff hxEq he
  have hbase : 1+x = ρ := by dsimp only [x]; ring
  rw [hbase] at Hb
  change |ρ^d-(1+(d:ℝ)*u+((d:ℝ)*((d:ℝ)-1)/2)*u^2-(d:ℝ)*gSq/2)| ≤
    (d:ℝ)*η*τ^2+J*τ^3 at Hb
  have hfin : (d:ℝ)*η*τ^2+J*τ^3 ≤ ε*τ^2 := by
    calc
      _ = ((d:ℝ)*η+J*τ)*τ^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hηd,hJsmall]) (sq_nonneg _)
  have hf := Hb.trans hfin
  simpa only [u,gSq,τ,sq_abs] using hf

end TuranConvex
