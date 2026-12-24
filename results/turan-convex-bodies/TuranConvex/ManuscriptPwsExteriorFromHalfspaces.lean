module
public import TuranConvex.ManuscriptPwsOpenUnionAE
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TuranConvex

public theorem manuscript_pws_ball_exterior_ae_zero_from_strict_halfspaces
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} (f : E → ℂ)
    (hzero : ∀ e : E, ‖e‖ = 1 → ∀ r : ℝ, 1 < r →
      f =ᵐ[μ.restrict {x | r < inner ℝ e x}] (fun _ => 0)) :
    f =ᵐ[μ.restrict {x | 1 < ‖x‖}] (fun _ => 0) := by
  let I := {p : E × ℝ // ‖p.1‖ = 1 ∧ 1 < p.2}
  let D (i : I) : Set E := {x | i.val.2 < inner ℝ i.val.1 x}
  have hO (i : I) : IsOpen (D i) :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hUnion : (⋃ i : I, D i) = {x : E | 1 < ‖x‖} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      change i.val.2 < inner ℝ i.val.1 x at hi
      have H := real_inner_le_norm i.val.1 x
      rw [i.property.1, one_mul] at H
      exact i.property.2.trans (hi.trans_le H)
    · intro hx
      change 1 < ‖x‖ at hx
      have hpos : 0 < ‖x‖ := zero_lt_one.trans hx
      let e : E := ‖x‖⁻¹ • x
      have he : ‖e‖ = 1 := by
        rw [show e = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hE : inner ℝ e x = ‖x‖ := by
        rw [show e = ‖x‖⁻¹ • x from rfl, real_inner_smul_left,
          real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      let r : ℝ := (1 + ‖x‖)/2
      have hr : 1 < r := by dsimp [r]; linarith
      have hrr : r < ‖x‖ := by dsimp [r]; linarith
      refine mem_iUnion.mpr ⟨⟨(e, r), he, hr⟩, ?_⟩
      change r < inner ℝ e x
      rw [hE]
      exact hrr
  rw [← hUnion]
  exact manuscript_ae_zero_on_open_union f D hO (fun i =>
    hzero i.val.1 i.property.1 i.val.2 i.property.2)

end TuranConvex
