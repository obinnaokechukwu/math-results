module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Complex.Trigonometric
import TuranConvex.ManuscriptActualInnerSmoothRadialBoundaryLayerFromFTC
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

open Set Metric Filter
open scoped Topology
namespace TuranConvex

/-- The actual directional derivative is uniformly bounded from the literal
cutoff row and real support heights. This is the nonmeasure part. -/
public theorem manuscript_actual_cutoff_directional_norm_bound_from_rows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) (hTsur : Function.Surjective T) (hT₀ : T 0=0)
    (h : E → ℝ) (hHeight : ∀ u : E, ‖u‖=1 → (1/2:ℝ)≤h u)
    (θ : E) (hθN : ‖θ‖=1) (t ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (F : E → ℂ) :
    let ζ := Complex.I * Complex.ofReal (-t/h θ)
    let e := fun y : E => Complex.exp (ζ*Complex.ofReal (inner ℝ θ y))
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    let D := fun r : ℝ => ε⁻¹ * deriv Real.smoothTransition ((1-r)/ε)
    (∀ x : E, x ≠ 0 →
      let u := ‖x‖⁻¹ • x
      fderiv ℝ F (T x) θ =
        e (T x) * (ζ*Complex.ofReal (C ‖x‖) -
          Complex.ofReal (D ‖x‖ * ((h u)⁻¹ * inner ℝ u θ)))) →
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ y : E,
      ‖fderiv ℝ F y θ‖ ≤ ‖fderiv ℝ F 0 θ‖+‖ζ‖+2*M₀ := by
  intro ζ e C D hRow
  obtain ⟨_,hDC,_,hDZ,_,_,_⟩ :=
    manuscript_actual_inner_smooth_radial_boundary_layer_from_FTC ε hε hε₁.le
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 1-ε) (b := (1:ℝ))).exists_bound_of_continuousOn
    hDC.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hDB (r : ℝ) : ‖D r‖ ≤ M₀ := by
    by_cases hr : r ∈ Icc (1-ε) 1
    · exact (hM r hr).trans (le_max_left _ _)
    · have hDr : D r = 0 := hDZ r hr
      rw [hDr,norm_zero]
      exact hM₀
  have hE₀ (y : E) : ‖e y‖ = 1 := by
    change ‖Complex.exp ((Complex.I*Complex.ofReal (-t/h θ)) *
      Complex.ofReal (inner ℝ θ y))‖ = 1
    rw [mul_assoc,← Complex.ofReal_mul,mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  have hNorm (y : E) : ‖fderiv ℝ F y θ‖ ≤ ‖fderiv ℝ F 0 θ‖+‖ζ‖+2*M₀ := by
    by_cases hy : y = 0
    · subst y
      linarith only [norm_nonneg ζ,hM₀]
    · obtain ⟨x,rfl⟩ := hTsur y
      have hx : x ≠ 0 := fun h => hy (by rw [h,hT₀])
      let u := ‖x‖⁻¹ • x
      have hxN : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖u‖ = 1 := by
        change ‖‖x‖⁻¹ • x‖ = 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hxN),inv_mul_cancel₀ hxN.ne']
      have hLow₁ : (1:ℝ)/2 ≤ h u := hHeight u hu
      have hH₀ : 0 < h u := lt_of_lt_of_le (div_pos zero_lt_one zero_lt_two) hLow₁
      have hIv : (h u)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ hH₀]
        linarith only [hLow₁]
      have hIP : |inner ℝ u θ| ≤ 1 := by
        simpa only [hu,hθN,mul_one] using abs_real_inner_le_norm u θ
      have hG₀ : |(h u)⁻¹*inner ℝ u θ| ≤ 2 := by
        rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hH₀.le)]
        exact (mul_le_mul_of_nonneg_left hIP (inv_nonneg.mpr hH₀.le)).trans
          (by rwa [mul_one])
      have hC₁ (r : ℝ) : ‖Complex.ofReal (C r)‖ ≤ 1 := by
        rw [Complex.norm_real,Real.norm_eq_abs]
        change |Real.smoothTransition ((1-r)/ε)| ≤ 1
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hPart₁ : ‖ζ*Complex.ofReal (C ‖x‖)‖ ≤ ‖ζ‖ := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hC₁ ‖x‖) (norm_nonneg ζ)).trans_eq (mul_one _)
      have hPart₂ : ‖Complex.ofReal (D ‖x‖*((h u)⁻¹*inner ℝ u θ))‖ ≤ 2*M₀ := by
        rw [Complex.norm_real,norm_mul,Real.norm_eq_abs,mul_comm]
        exact mul_le_mul hG₀ (by simpa only [Real.norm_eq_abs] using hDB ‖x‖)
          (abs_nonneg _) zero_le_two
      rw [hRow x hx,norm_mul,hE₀,one_mul]
      exact (norm_sub_le _ _).trans ((add_le_add hPart₁ hPart₂).trans
        (by linarith only [norm_nonneg (fderiv ℝ F 0 θ)]))
  exact ⟨M₀,hM₀,hNorm⟩

end TuranConvex
