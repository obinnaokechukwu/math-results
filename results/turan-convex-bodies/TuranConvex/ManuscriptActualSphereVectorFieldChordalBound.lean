module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

public section
namespace TuranConvex

/-- The geometric C² compactness bridge for a vector-valued sphere
field: bounded field and bounded derivative of its radial extension
on the unit sphere imply uniform chordal Lipschitz. Applied to the
tangent-gradient field, this is the equicontinuity mechanism behind
the actual C²-to-C¹ subsequence. -/
theorem manuscript_actual_sphere_vector_field_chordal_bound
    {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : E → Y) (D : E → E →L[ℝ] Y)
    (B M : ℝ) (hB : 0 ≤ B)
    (hval : ∀ x : E, ‖x‖ = 1 → ‖F x‖ ≤ B)
    (hgrad : ∀ x : E, ‖x‖ = 1 → ‖D x‖ ≤ M)
    (hF : ∀ x : E, ‖x‖ = 1 →
      HasFDerivAt (fun y : E => F (‖y‖⁻¹ • y)) (D x) x)
    (θ v : E) (hθ : ‖θ‖ = 1) (hv : ‖v‖ = 1) :
    ‖F v-F θ‖ ≤ max (2*B) (2*M)*‖v-θ‖ := by
  let d := v-θ
  let f : E → Y := fun y => F (‖y‖⁻¹ • y)
  have hScale (x : E) (hx : x ≠ 0) :
      HasFDerivAt f (‖x‖⁻¹ • D (‖x‖⁻¹ • x)) x := by
    let a : ℝ := ‖x‖⁻¹
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ha : 0 < a := inv_pos.mpr hp
    have hun : ‖a • x‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,show a*‖x‖ = 1 from inv_mul_cancel₀ hp.ne']
    have heq (y : E) : ‖a • y‖⁻¹ • (a • y) = ‖y‖⁻¹ • y := by
      by_cases hy : y = 0
      · simp [hy]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,smul_smul]
      have hh : (a*‖y‖)⁻¹*a = ‖y‖⁻¹ := by
        field_simp [ha.ne',norm_ne_zero_iff.mpr hy]
      rw [hh]
    have hlin : HasFDerivAt (fun y : E => a • y) (a • ContinuousLinearMap.id ℝ E) x :=
      HasFDerivAt.const_smul (hasFDerivAt_id x) a
    have hcomp := (hF (a•x) hun).comp x hlin
    have hcoef : (D (a•x)).comp (a • ContinuousLinearMap.id ℝ E) = a • D (a•x) := by
      ext w
      change D (a•x) (a•w) = a • D (a•x) w
      exact map_smul _ _ _
    rw [hcoef] at hcomp
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (congrArg F (heq y)).symm)
  by_cases hd : ‖d‖ ≤ 1
  · let q : ℝ → E := fun r => θ+r•d
    have hlow : ∀ r ∈ Set.Icc (0:ℝ) 1, (1:ℝ)/2 ≤ ‖q r‖ := by
      intro r hr
      have hr₀ := hr.1
      have hr₁ := hr.2
      by_cases ha : r ≤ (1:ℝ)/2
      · have hh : ‖θ‖ ≤ ‖q r‖+‖r•d‖ := by
          simpa only [q,add_sub_cancel_right] using norm_sub_le (q r) (r•d)
        rw [hθ,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr₀] at hh
        have hm := mul_le_mul_of_nonneg_left hd hr₀
        linarith
      · have hother : q r = v-(1-r)•d := by
          change θ+r•d = v-(1-r)•d
          rw [sub_smul,one_smul]
          dsimp only [d]
          abel
        have hh : ‖v‖ ≤ ‖q r‖+‖(1-r)•d‖ := by
          simpa only [hother,sub_add_cancel] using norm_add_le (q r) ((1-r)•d)
        have hb : 0 ≤ 1-r := sub_nonneg.mpr hr₁
        rw [hv,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb] at hh
        have hm := mul_le_mul_of_nonneg_left hd hb
        linarith
    let j : ℝ → Y := fun r => f (q r)
    let dj : ℝ → Y := fun r => ‖q r‖⁻¹ • D (‖q r‖⁻¹ • q r) d
    have hj : ∀ r ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt j (dj r) (Set.Icc 0 1) r := by
      intro r hr
      have hp : 0 < ‖q r‖ := by linarith only [hlow r hr]
      have hD := hScale (q r) (norm_pos_iff.mp hp)
      have hq : HasDerivAt q d r := by
        have hq' : HasDerivAt (fun t : ℝ => t•d) d r := by
          simpa only [id,one_smul] using (hasDerivAt_id r).smul_const d
        have hh := HasDerivAt.add (hasDerivAt_const r θ) hq'
        change HasDerivAt (fun t : ℝ => θ+t•d) (0+d) r at hh
        rw [zero_add] at hh
        exact hh
      exact (hD.comp_hasDerivAt r hq).hasDerivWithinAt
    have hb : ∀ r ∈ Set.Ico (0:ℝ) 1, ‖dj r‖ ≤ (2*M)*‖d‖ := by
      intro r hr
      have hl := hlow r ⟨hr.1,hr.2.le⟩
      have hp : 0 < ‖q r‖ := by linarith
      have hn : ‖‖q r‖⁻¹ • q r‖ = 1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
      have hi : ‖q r‖⁻¹ ≤ 2 := by
        rw [inv_eq_one_div]
        exact (div_le_iff₀ hp).2 (by linarith)
      have hOp := (D (‖q r‖⁻¹ • q r)).le_opNorm d
      have hDb := hOp.trans (mul_le_mul_of_nonneg_right (hgrad _ hn) (norm_nonneg _))
      change ‖‖q r‖⁻¹ • D (‖q r‖⁻¹ • q r) d‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
      have hm := mul_le_mul hi hDb (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      simpa only [mul_assoc] using hm
    have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' hj hb
    have h₀ : q 0 = θ := by simp [q]
    have h₁ : q 1 = v := by simp [q,d,add_comm θ]
    change ‖f (q 1)-f (q 0)‖ ≤ (2*M)*‖d‖ at hh
    rw [h₁,h₀] at hh
    have hh' : ‖F v-F θ‖ ≤ (2*M)*‖d‖ := by
      simpa only [f,hv,hθ,inv_one,one_smul] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · have hd₁ : 1 ≤ ‖d‖ := (lt_of_not_ge hd).le
    calc
      ‖F v-F θ‖ ≤ ‖F v‖+‖F θ‖ := norm_sub_le _ _
      _ ≤ 2*B := by linarith [hval v hv,hval θ hθ]
      _ ≤ (2*B)*‖d‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hd₁ (mul_nonneg (by norm_num) hB)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

end TuranConvex
