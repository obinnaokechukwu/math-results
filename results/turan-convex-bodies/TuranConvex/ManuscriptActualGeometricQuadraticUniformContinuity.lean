module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace TuranConvex

private theorem sqDiffUniform (x y B δ : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hd : |x-y| ≤ δ) : |x^2-y^2| ≤ 2*B*δ := by
  have heq : x^2-y^2 = (x-y)*(x+y) := by ring
  have hsum : |x+y| ≤ B+B := (abs_add_le _ _).trans (add_le_add hx hy)
  rw [heq,abs_mul]
  calc
    _ ≤ δ*(B+B) := mul_le_mul hd hsum (abs_nonneg _) ((abs_nonneg _).trans hd)
    _ = _ := by ring

/-- Quantitative continuity of the exact geometric 𝒬 functional on
the literal angular law, sufficient for the uniform C¹ path limit in
TeX line 1009. The gradient input is the actual tangent field. -/
public theorem manuscript_actual_geometric_quadratic_uniform_continuity
    {d : ℕ}
    (F F₀ : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (G G₀ : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → EuclideanSpace ℝ (Fin (d+1)))
    (B M δF δG : ℝ)
    (hF : Measurable F) (hF₀ : Measurable F₀) (hG : Measurable G) (hG₀ : Measurable G₀)
    (hFb : ∀ θ, |F θ| ≤ B) (hF₀b : ∀ θ, |F₀ θ| ≤ B)
    (hGb : ∀ θ, ‖G θ‖ ≤ M) (hG₀b : ∀ θ, ‖G₀ θ‖ ≤ M)
    (hFdiff : ∀ θ, |F θ-F₀ θ| ≤ δF)
    (hGdiff : ∀ θ, ‖G θ-G₀ θ‖ ≤ δG) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let D : ℝ := (d+1:ℕ)
    let Q := fun (f : sphere (0:E) 1 → ℝ) (g : sphere (0:E) 1 → E) =>
      D/2*(∫ θ, ‖g θ‖^2 ∂σ)-D^2*((∫ θ,(f θ)^2 ∂σ)-(∫ θ,f θ ∂σ)^2)
    |Q F G-Q F₀ G₀| ≤ D*M*δG+4*D^2*B*δF := by
  intro E μ ν σ D Q
  let T := sphere (0:E) 1
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have hνf : ν univ ≠ ∞ := (measure_lt_top ν univ).ne
  have hσ : σ univ = 1 := by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hν0 hνf]
  have : IsProbabilityMeasure σ := ⟨hσ⟩
  have intOfBound (f : T → ℝ) (C : ℝ) (hf : Measurable f) (hb : ∀ θ, |f θ| ≤ C) :
      Integrable f σ := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun θ => by simpa only [Real.norm_eq_abs] using hb θ)
  have meanBound (f : T → ℝ) (C : ℝ) (hf : Measurable f) (hb : ∀ θ, |f θ| ≤ C) :
      |∫ θ,f θ ∂σ| ≤ C := by
    have hi := intOfBound f C hf hb
    have hnorm := norm_integral_le_integral_norm f (μ := σ)
    have hh := integral_mono_ae hi.norm (integrable_const C)
      (Eventually.of_forall fun θ => by simpa only [Real.norm_eq_abs] using hb θ)
    rw [integral_const,probReal_univ,one_smul] at hh
    simpa only [Real.norm_eq_abs] using hnorm.trans hh
  have meanDiff (f f₀ : T → ℝ) (C : ℝ) (hf : Measurable f) (hf₀ : Measurable f₀)
      (hi : Integrable f σ) (hi₀ : Integrable f₀ σ) (hb : ∀ θ, |f θ-f₀ θ| ≤ C) :
      |(∫ θ,f θ ∂σ)-(∫ θ,f₀ θ ∂σ)| ≤ C := by
    rw [←integral_sub hi hi₀]
    exact meanBound _ C (hf.sub hf₀) hb
  have fi := intOfBound F B hF hFb
  have fi₀ := intOfBound F₀ B hF₀ hF₀b
  have hmb := meanBound F B hF hFb
  have hm₀b := meanBound F₀ B hF₀ hF₀b
  have hmd := meanDiff F F₀ δF hF hF₀ fi fi₀ hFdiff
  have hmsq := sqDiffUniform _ _ B δF hmb hm₀b hmd
  have fb2 (θ : T) : |(F θ)^2| ≤ B^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hFb θ) 2
  have f₀b2 (θ : T) : |(F₀ θ)^2| ≤ B^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hF₀b θ) 2
  have gb2 (θ : T) : |‖G θ‖^2| ≤ M^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGb θ) 2
  have g₀b2 (θ : T) : |‖G₀ θ‖^2| ≤ M^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hG₀b θ) 2
  have fu := meanDiff (fun θ => (F θ)^2) (fun θ => (F₀ θ)^2) (2*B*δF)
    (hF.pow_const 2) (hF₀.pow_const 2)
    (intOfBound _ _ (hF.pow_const 2) fb2)
    (intOfBound _ _ (hF₀.pow_const 2) f₀b2)
    (fun θ => sqDiffUniform _ _ B δF (hFb θ) (hF₀b θ) (hFdiff θ))
  have gv := meanDiff (fun θ => ‖G θ‖^2) (fun θ => ‖G₀ θ‖^2) (2*M*δG)
    (hG.norm.pow_const 2) (hG₀.norm.pow_const 2)
    (intOfBound _ _ (hG.norm.pow_const 2) gb2)
    (intOfBound _ _ (hG₀.norm.pow_const 2) g₀b2)
    (fun θ => sqDiffUniform _ _ M δG
      (by simpa only [abs_of_nonneg (norm_nonneg _)] using hGb θ)
      (by simpa only [abs_of_nonneg (norm_nonneg _)] using hG₀b θ)
      ((abs_norm_sub_norm_le (G θ) (G₀ θ)).trans (hGdiff θ)))
  let u := (∫ θ,(F θ)^2 ∂σ)-(∫ θ,(F₀ θ)^2 ∂σ)
  let v := (∫ θ,‖G θ‖^2 ∂σ)-(∫ θ,‖G₀ θ‖^2 ∂σ)
  let m := (∫ θ,F θ ∂σ)^2-(∫ θ,F₀ θ ∂σ)^2
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have heq : Q F G-Q F₀ G₀ = D/2*v-D^2*(u-m) := by
    dsimp [Q,u,v,m]
    ring
  rw [heq,sub_eq_add_neg]
  calc
    _ ≤ |D/2*v|+|-(D^2*(u-m))| := abs_add_le _ _
    _ = D/2*|v|+D^2*|u-m| := by
      rw [abs_neg,abs_mul (D/2) v,abs_mul (D^2) (u-m),
        abs_of_nonneg (div_nonneg hD zero_le_two),abs_of_nonneg (sq_nonneg D)]
    _ ≤ D/2*(2*M*δG)+D^2*(2*B*δF+2*B*δF) := by
      apply add_le_add (mul_le_mul_of_nonneg_left gv (div_nonneg hD zero_le_two))
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      calc
        _ = |u+(-m)| := by rw [sub_eq_add_neg]
        _ ≤ |u|+|-m| := abs_add_le _ _
        _ = |u|+|m| := by rw [abs_neg]
        _ ≤ _ := add_le_add fu hmsq
    _ = _ := by ring

end TuranConvex
