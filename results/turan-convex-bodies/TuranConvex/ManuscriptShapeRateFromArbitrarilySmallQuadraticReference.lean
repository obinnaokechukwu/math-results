module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- The final two-stage numerical cutoff used by the original C¹
shape theorem. A fixed reference may have arbitrary constants and
its own cutoff; only A and C in its concluding bounds are uniform.
Neither a uniform degree bound nor a simultaneous choice of the
reference and shape parameter is needed. -/
public theorem manuscript_shape_rate_from_arbitrarily_small_quadratic_reference
    {T : Type*} (V : ℝ → ℝ) (dist : ℝ → T → ℝ) (competitor : ℝ → T → Prop)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hRef : ∀ z > 0, ∃ Q : ℝ, |Q| ≤ z ∧
      ∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        let B := (4*Q+e)*s^2
        0 ≤ V s ∧ V s ≤ A*B ∧
        ∀ f : T, competitor s f → dist s f ≤ C*(Real.sqrt B+B)) :
    ∀ ε > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
      0 ≤ V s ∧ V s ≤ ε*s^2 ∧ ∀ f : T, competitor s f → dist s f ≤ ε* |s| := by
  intro ε hε
  let t := min 1 (ε/(2*(C+1)))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  let a := min (t^2) (ε/(A+1))
  have ha : 0 < a := lt_min (pow_pos ht 2) (div_pos hε (by positivity))
  obtain ⟨Q,hQ,hRefQ⟩ := hRef (a/8) (by positivity)
  obtain ⟨aShape,haShape,hShape⟩ := hRefQ (a/2) (half_pos ha)
  have hQup : 4*Q+a/2 ≤ a := by linarith only [(abs_le.mp hQ).2]
  refine ⟨min aShape 1,lt_min haShape zero_lt_one,?_⟩
  intro s hs hsmall
  have hsShape := hsmall.trans_le (min_le_left _ _)
  have hs1 : |s| ≤ 1 := (hsmall.trans_le (min_le_right _ _)).le
  obtain ⟨hV0,hV,hShapeF⟩ := hShape s hs hsShape
  let B := (4*Q+a/2)*s^2
  have hBa : B ≤ a*s^2 := mul_le_mul_of_nonneg_right hQup (sq_nonneg s)
  have hBV : A*B ≤ ε*s^2 := by
    have haM : a ≤ ε/(A+1) := min_le_right _ _
    have hh := (le_div_iff₀ (by positivity : 0 < A+1)).mp haM
    have hm : A*a ≤ ε := by nlinarith only [hh,ha.le]
    calc
      _ ≤ A*(a*s^2) := mul_le_mul_of_nonneg_left hBa hA
      _ = (A*a)*s^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  refine ⟨hV0,hV.trans hBV,?_⟩
  intro f hf
  have hat : a ≤ t^2 := min_le_left _ _
  have hBs : B ≤ (t* |s|)^2 := by
    calc
      _ ≤ a*s^2 := hBa
      _ ≤ t^2*s^2 := mul_le_mul_of_nonneg_right hat (sq_nonneg _)
      _ = _ := by rw [mul_pow,sq_abs]
  have hSqrt : Real.sqrt B ≤ t* |s| :=
    (Real.sqrt_le_sqrt hBs).trans (by rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg ht.le (abs_nonneg _))])
  have htSq : t^2 ≤ t := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hsSq : s^2 ≤ |s| := by
    rw [← sq_abs s]
    nlinarith only [mul_nonneg (abs_nonneg s) (sub_nonneg.mpr hs1)]
  have hBs' : B ≤ t* |s| := by
    calc
      _ ≤ a*s^2 := hBa
      _ ≤ t^2*s^2 := mul_le_mul_of_nonneg_right hat (sq_nonneg _)
      _ ≤ t* |s| := mul_le_mul htSq hsSq (sq_nonneg _) ht.le
  have htC := (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp
    (show t ≤ ε/(2*(C+1)) from min_le_right _ _)
  have hCfin : C*(2*t) ≤ ε := by nlinarith only [htC,ht.le]
  calc
    _ ≤ C*(Real.sqrt B+B) := hShapeF f hf
    _ ≤ C*(t* |s|+t* |s|) := mul_le_mul_of_nonneg_left (add_le_add hSqrt hBs') hC
    _ = (C*(2*t))* |s| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCfin (abs_nonneg _)

end TuranConvex
