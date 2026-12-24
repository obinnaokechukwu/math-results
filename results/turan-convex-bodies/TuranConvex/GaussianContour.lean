module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
open MeasureTheory Filter
open scoped Topology
namespace TuranConvex

private noncomputable def ck (G : ℂ → ℂ) (ε s : ℝ) (z : ℂ) := G z * Complex.exp (-(ε:ℂ)*z^2+Complex.I*s*z)

private theorem majorant (A B y ε : ℝ) (hε : 0<ε) :
    Integrable (fun r : ℝ ↦ (A+B*(|r|+y))*Real.exp (-ε*r^2)) := by
  have h1 := integrable_exp_neg_mul_sq hε
  have h2 := (integrable_mul_exp_neg_mul_sq hε).norm
  have hab : Integrable (fun r : ℝ ↦ |r| * Real.exp (-ε*r^2)) := by
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using h2
  convert (h1.const_mul (A+B*y)).add (hab.const_mul B) using 1
  ext r
  dsimp;ring

private theorem shifted_majorant (G : ℂ → ℂ) (A B : ℝ) (hB : 0≤B)
    (hg : ∀ z : ℂ, ‖G z‖ ≤ (A+B*‖z‖)*Real.exp |z.im|) (ε s r y : ℝ) (hy : 0≤y) :
    ‖ck G ε s ((r:ℂ)+y*Complex.I)‖ ≤ Real.exp (ε*y^2-(s-1)*y)*
      ((A+B*(|r|+y))*Real.exp (-ε*r^2)) := by
  let z := (r:ℂ)+y*Complex.I
  have hz : ‖z‖ ≤ |r|+y := by
    simpa [z,norm_mul,Real.norm_eq_abs,abs_of_nonneg hy] using norm_add_le (r:ℂ) ((y:ℂ)*Complex.I)
  have hzi : z.im=y := by simp [z]
  have hRe : (-(ε:ℂ)*z^2+Complex.I*s*z).re= -ε*r^2+ε*y^2-s*y := by
    simp [z,pow_two,Complex.mul_re,Complex.mul_im];ring
  change ‖G z * Complex.exp _‖ ≤ _
  rw [norm_mul,Complex.norm_exp,hRe]
  calc
    _ ≤ ((A+B*‖z‖)*Real.exp |z.im|)*Real.exp (-ε*r^2+ε*y^2-s*y) :=
      mul_le_mul_of_nonneg_right (hg z) (Real.exp_pos _).le
    _ ≤ ((A+B*(|r|+y))*Real.exp y)*Real.exp (-ε*r^2+ε*y^2-s*y) := by
      rw [hzi,abs_of_nonneg hy]; gcongr
    _ = _ := by
      rw [mul_assoc,←Real.exp_add,mul_left_comm,←Real.exp_add]
      congr 2;ring

private theorem ck_integrable (G : ℂ → ℂ) (hG : Differentiable ℂ G) (A B : ℝ)
    (hB : 0≤B) (hg : ∀ z : ℂ, ‖G z‖ ≤ (A+B*‖z‖)*Real.exp |z.im|)
    (ε s y : ℝ) (hε : 0<ε) (hy : 0≤y) :
    Integrable (fun r : ℝ ↦ ck G ε s ((r:ℂ)+y*Complex.I)) := by
  apply ((majorant A B y ε hε).const_mul (Real.exp (ε*y^2-(s-1)*y))).mono'
  · apply Continuous.aestronglyMeasurable
    have hc := hG.continuous;dsimp [ck]; fun_prop
  · exact Eventually.of_forall (fun r ↦ shifted_majorant G A B hB hg ε s r y hy)

private theorem gaussian_poly_tendsto (A B η ε : ℝ) (hε : 0<ε) :
    Tendsto (fun r : ℝ ↦ (A+B*(r+η))*Real.exp (-ε*r^2)) atTop (𝓝 0) := by
  have hg : Tendsto (fun x : ℝ ↦ Real.exp (-(1/2:ℝ)*x)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num : -(1/2:ℝ)<0)).mpr tendsto_id)
  have hz (p : ℝ) : Tendsto (fun r : ℝ ↦ r^p*Real.exp (-ε*r^2)) atTop (𝓝 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hε p).tendsto_zero_of_tendsto hg
  have h0 : Tendsto (fun r : ℝ ↦ Real.exp (-ε*r^2)) atTop (𝓝 0) := by simpa using hz 0
  have h1 : Tendsto (fun r : ℝ ↦ r*Real.exp (-ε*r^2)) atTop (𝓝 0) := by simpa using hz 1
  convert (h0.const_mul (A+B*η)).add (h1.const_mul B) using 1
  · ext r;ring
  · simp

private theorem side_vanish (G : ℂ → ℂ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hg : ∀ z : ℂ, ‖G z‖ ≤ (A+B*‖z‖)*Real.exp |z.im|) (ε s η σ : ℝ)
    (hε : 0<ε) (hη : 0≤η) (hσ : |σ|=1) :
    Tendsto (fun R : ℝ ↦ ∫ y : ℝ in 0..η, ck G ε s ((σ*R:ℝ)+y*Complex.I)) atTop (𝓝 0) := by
  let C := Real.exp (ε*η^2+(|s|+1)*η)
  have hp := (gaussian_poly_tendsto A B η ε hε).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g:=fun R : ℝ ↦ C*((A+B*(R+η))*Real.exp (-ε*R^2))*η)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=C*((A+B*(R+η))*Real.exp (-ε*R^2))) ?_).trans
    · simp [abs_of_nonneg hη]
    · intro y hy
      rw [Set.uIoc_of_le hη] at hy
      have hy0 := hy.1.le
      have hy2 := hy.2
      have ha : |σ*R| = R := by rw [abs_mul,hσ,one_mul,abs_of_nonneg hR]
      have hs2 : (σ*R)^2=R^2 := by rw [←sq_abs (σ*R),ha]
      have hweight := shifted_majorant G A B hB hg ε s (σ*R) y hy0
      rw [ha,hs2] at hweight
      apply hweight.trans
      have hyy : y^2≤η^2 := by nlinarith
      have hsy : -(s-1)*y ≤ (|s|+1)*η := calc
        _ ≤ (|s|+1)*y := by gcongr;linarith [neg_abs_le s]
        _ ≤ _ := by gcongr
      have hex : ε*y^2-(s-1)*y ≤ ε*η^2+(|s|+1)*η := by nlinarith [mul_le_mul_of_nonneg_left hyy hε.le]
      dsimp [C];gcongr
  · simpa using hp.mul_const η


/-- Horizontal Gaussian contour shift for the angular inverse of an entire function of type one. -/
theorem gaussian_contour_shift (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hg : ∀ z : ℂ, ‖G z‖ ≤ (A+B*‖z‖)*Real.exp |z.im|)
    (ε s η : ℝ) (hε : 0<ε) (hη : 0≤η) :
    let k := fun z : ℂ ↦ G z*Complex.exp (-(ε:ℂ)*z^2+Complex.I*s*z)
    (∫ r : ℝ, k r) = ∫ r : ℝ, k ((r:ℂ)+η*Complex.I) := by
  let k := ck G ε s
  have hk : Differentiable ℂ k := by change Differentiable ℂ (fun z : ℂ ↦ G z * Complex.exp (-(ε:ℂ)*z^2+Complex.I*s*z));fun_prop
  have hboth (y : ℝ) (hy : 0≤y) := ck_integrable G hG A B hB hg ε s y hε hy
  have hi : Integrable (fun r : ℝ ↦ k r) := by simpa [k] using hboth 0 le_rfl
  have h1 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have h2 := intervalIntegral_tendsto_integral (hboth η hη) tendsto_neg_atTop_atBot tendsto_id
  let H0 := fun R : ℝ ↦ ∫ r : ℝ in -R..R, k r
  let Hη := fun R : ℝ ↦ ∫ r : ℝ in -R..R, k ((r:ℂ)+η*Complex.I)
  let V := fun (x : ℝ) ↦ ∫ y : ℝ in 0..η, k ((x:ℂ)+y*Complex.I)
  have hrec (R : ℝ) : H0 R - Hη R + Complex.I*V R - Complex.I*V (-R)=0 := by
    have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn k (-R) (R+η*Complex.I) hk.differentiableOn
    simpa [H0,Hη,V,Complex.mul_re,Complex.mul_im] using H
  have hV₁ : Tendsto V atTop (𝓝 0) := by simpa [V,k] using side_vanish G A B hA hB hg ε s η 1 hε hη (by norm_num)
  have hV₂ : Tendsto (fun R : ℝ ↦ V (-R)) atTop (𝓝 0) := by
    simpa [V,k] using side_vanish G A B hA hB hg ε s η (-1) hε hη (by norm_num)
  have hL := (((h1.sub h2).add (hV₁.const_mul Complex.I)).sub (hV₂.const_mul Complex.I))
  have hL' : Tendsto (fun R : ℝ ↦ H0 R - Hη R + Complex.I*V R - Complex.I*V (-R)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun R ↦ (hrec R).symm)
  have hEq := tendsto_nhds_unique hL hL'
  exact sub_eq_zero.mp (by simpa [k,ck] using hEq)
/-- The shift gives decay with exponent εη²−(s−1)η, without a tail assumption on G. -/
theorem gaussian_contour_decay (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hg : ∀ z : ℂ, ‖G z‖ ≤ (A+B*‖z‖)*Real.exp |z.im|)
    (ε s η : ℝ) (hε : 0<ε) (hη : 0≤η) :
    ‖∫ r : ℝ, G r*Complex.exp (-(ε:ℂ)*(r:ℂ)^2+Complex.I*s*r)‖ ≤
      Real.exp (ε*η^2-(s-1)*η)*(∫ r : ℝ, (A+B*(|r|+η))*Real.exp (-ε*r^2)) := by
  let k := ck G ε s
  change ‖∫ r : ℝ, k r‖ ≤ _
  have heq := gaussian_contour_shift G hG A B hA hB hg ε s η hε hη
  change (∫ r : ℝ, k r) = _ at heq
  rw [heq]
  calc
    _ ≤ ∫ r : ℝ, ‖k ((r:ℂ)+η*Complex.I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r : ℝ, Real.exp (ε*η^2-(s-1)*η)*((A+B*(|r|+η))*Real.exp (-ε*r^2)) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((majorant A B η ε hε).const_mul _) (Eventually.of_forall fun r ↦ shifted_majorant G A B hB hg ε s r η hη)
    _ = _ := integral_const_mul _ _
end TuranConvex
