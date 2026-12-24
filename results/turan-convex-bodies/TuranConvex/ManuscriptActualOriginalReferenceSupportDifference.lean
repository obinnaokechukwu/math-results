module
public import TuranConvex.CompareShapeVariationEuclideanPolynomialContDiff
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Set Metric
namespace TuranConvex

/-- The fixed even polynomial reference p and actual original body
support path have support discrepancy O(|s|), with its own constant
depending on p but independent of the later competitor. No uniform
bound over polynomial degrees is assumed or needed. -/
public theorem manuscript_actual_original_reference_support_difference
    {d : ℕ} (K L : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (P : MvPolynomial (Fin (d+1)) ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let p (x : E) := MvPolynomial.eval x.ofLp P
    let h (X : Set E) (θ : S) := sSup ((fun z => inner ℝ (θ:E) z) '' X)
    ContinuousOn F₀ S →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ ∈ S, |F s θ-F₀ θ| < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ θ : E, ‖θ‖ = 1 →
      sSup ((fun z : E => inner ℝ z θ) '' K s) = 1+s*F s θ) →
    (∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ → ∀ θ : E, ‖θ‖ = 1 →
      sSup ((fun z : E => inner ℝ z θ) '' L s) = 1+s*p θ) →
    ∃ C ≥ 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ → ∀ θ : S,
      |h (K s) θ-h (L s) θ| ≤ C*|s| := by
  intro E S p h hF₀ hconv hK hL
  have hFnorm : ContinuousOn (fun x : E => ‖F₀ x‖) S := hF₀.norm
  obtain ⟨C₀,hC₀⟩ := ((isCompact_sphere (0:E) 1).image_of_continuousOn hFnorm).bddAbove
  let C := max C₀ 0+1
  have hC : 0 ≤ C := add_nonneg (le_max_right _ _) zero_le_one
  obtain ⟨δK,hδK,hFclose⟩ := hconv 1 zero_lt_one
  have hF (s : ℝ) (hs : s ≠ 0) (hsmall : |s| < δK) (θ : E) (hθ : θ ∈ S) :
      |F s θ| ≤ C := by
    have hb : ‖F₀ θ‖ ≤ C₀ := hC₀ ⟨θ,hθ,rfl⟩
    have he := (abs_add_le (F s θ-F₀ θ) (F₀ θ))
    rw [sub_add_cancel] at he
    rw [Real.norm_eq_abs] at hb
    linarith only [he,hb,hFclose s hs hsmall θ hθ,le_max_left C₀ (0:ℝ)]
  have hp : Continuous p := (compareShapeVariation_euclideanPolynomial_contDiff (d+1) P).continuous
  have hpabs : ContinuousOn (fun x : E => ‖p x‖) S := hp.norm.continuousOn
  obtain ⟨B,hB⟩ := ((isCompact_sphere (0:E) 1).image_of_continuousOn hpabs).bddAbove
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  obtain ⟨δL,hδL,hLp⟩ := hL
  refine ⟨C+B',add_nonneg hC hB',min δK δL,lt_min hδK hδL,?_⟩
  intro s hs hsmall θ
  have hθ : ‖(θ:E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hk : h (K s) θ = 1+s*F s (θ:E) := by
    change sSup ((fun z : E => inner ℝ (θ:E) z) '' K s) = _
    have heq : (fun z : E => inner ℝ (θ:E) z) = (fun z : E => inner ℝ z (θ:E)) :=
      funext (fun z => real_inner_comm _ _)
    rw [heq]
    exact hK s hs (θ:E) hθ
  have hl : h (L s) θ = 1+s*p (θ:E) := by
    change sSup ((fun z : E => inner ℝ (θ:E) z) '' L s) = _
    have heq : (fun z : E => inner ℝ (θ:E) z) = (fun z : E => inner ℝ z (θ:E)) :=
      funext (fun z => real_inner_comm _ _)
    rw [heq]
    exact hLp s hs (hsmall.trans_le (min_le_right _ _)) (θ:E) hθ
  have hfB := hF s hs (hsmall.trans_le (min_le_left _ _)) (θ:E) θ.property
  have hpB : |p (θ:E)| ≤ B' := by
    have hh : ‖p (θ:E)‖ ≤ B := hB ⟨θ,θ.property,rfl⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (le_max_left _ _)
  rw [hk,hl]
  have heq : 1+s*F s (θ:E)-(1+s*p (θ:E)) = s*(F s (θ:E)-p (θ:E)) := by ring
  rw [heq,abs_mul]
  calc
    _ ≤ |s| *(|F s (θ:E)| +|p (θ:E)|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ ≤ |s| *(C+B') := mul_le_mul_of_nonneg_left (add_le_add hfB hpB) (abs_nonneg _)
    _ = _ := mul_comm _ _

end TuranConvex
