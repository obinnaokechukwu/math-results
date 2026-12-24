module

public import TuranConvex.ManuscriptCapDyadicTelescope
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TuranConvex.ManuscriptPositiveSmoothFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set
open scoped ContDiff
namespace TuranConvex

/-- Shared fixed physical cap mask, used at y and at -y. -/
@[expose] public noncomputable def manuscriptLatitudeCapMask (y : ℝ) : ℝ :=
  Real.smoothTransition (8*y-6)

/-- Original central mask after the two real cap masks are removed. -/
@[expose] public noncomputable def manuscriptLatitudeCentralMask (y : ℝ) : ℝ :=
  1-manuscriptLatitudeCapMask y-manuscriptLatitudeCapMask (-y)

public theorem manuscript_latitude_physical_masks_data :
    (∀ y : ℝ, y≤3/4 → manuscriptLatitudeCapMask y=0) ∧
    (∀ y : ℝ, 7/8≤y → manuscriptLatitudeCapMask y=1) ∧
    (∀ y : ℝ, 0≤manuscriptLatitudeCapMask y ∧ manuscriptLatitudeCapMask y≤1) ∧
    (∀ n : ℕ, ContDiff ℝ n manuscriptLatitudeCapMask ∧
      ContDiff ℝ n manuscriptLatitudeCentralMask) ∧
    tsupport manuscriptLatitudeCentralMask⊆Icc (-7/8:ℝ) (7/8) := by
  have h₀ (y : ℝ) (hy : y≤3/4) : manuscriptLatitudeCapMask y=0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith only [hy])
  have h₁ (y : ℝ) (hy : 7/8≤y) : manuscriptLatitudeCapMask y=1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [hy])
  refine ⟨h₀,h₁,fun y => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    ?_,?_⟩
  · intro n
    have h : ContDiff ℝ n manuscriptLatitudeCapMask :=
      (Real.smoothTransition.contDiff (n := (n:ℕ∞))).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact ⟨h,(contDiff_const.sub h).sub (h.comp contDiff_id.neg)⟩
  · apply closure_minimal _ isClosed_Icc
    intro y hy
    by_contra h
    apply hy
    change 1-manuscriptLatitudeCapMask y-manuscriptLatitudeCapMask (-y)=0
    by_cases hL : y < -7/8
    · rw [h₀ y (by linarith only [hL]),h₁ (-y) (by linarith only [hL]),sub_zero,sub_self]
    · have hR : 7/8<y := lt_of_not_ge (fun k => h ⟨le_of_not_gt hL,k⟩)
      rw [h₁ y hR.le,h₀ (-y) (by linarith only [hR]),sub_self,sub_zero]

/-- Exact globally smooth extension of the TRUE cap radial area row
after r=R*w and extraction of R^(m+1). It includes both the actual
cap mask and the telescope's dyadic annular cutoff. Its support
never sees the regularized square root, including at R=0. -/
public theorem manuscript_scaled_cap_radial_weight_row (m : ℕ) :
    ∃ W : ℝ × ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n W) ∧
      (∀ R : ℝ, tsupport (fun w : ℝ => W (R,w)) ⊆ Icc (1/2:ℝ) (9/8)) ∧
      ∀ R w : ℝ, |R*w|≤3/4 →
        W (R,w)=(w^m/Real.sqrt (1-(R*w)^2))*
          manuscriptLatitudeCapMask (Real.sqrt (1-(R*w)^2))*
          manuscriptCapDyadicAnnularCutoff w := by
  let r := fun u : ℝ × ℝ => u.1*u.2
  let k := fun u : ℝ × ℝ => Real.sqrt (manuscriptPositiveSmoothFloor (1/8) (1-(r u)^2))
  let W := fun u : ℝ × ℝ => (u.2^m/k u)*manuscriptLatitudeCapMask (k u)*
    manuscriptCapDyadicAnnularCutoff u.2
  obtain ⟨hPos,hEq,hF⟩ := manuscript_positive_smooth_floor_data (1/8)
    (by norm_num : (0:ℝ)<1/8)
  have hAnn := manuscript_cap_dyadic_cutoff_data.2.2.2.2
  have hMask := manuscript_latitude_physical_masks_data.2.2.2.1
  refine ⟨W,?_,?_,?_⟩
  · intro n
    have hr : ContDiff ℝ n r := contDiff_fst.mul contDiff_snd
    have hk : ContDiff ℝ n k := ((hF n).comp (contDiff_const.sub (hr.pow 2))).sqrt
      (fun u => (hPos _).ne')
    exact (((contDiff_snd.pow m).div hk
      (fun u => (Real.sqrt_pos.mpr (hPos _)).ne')).mul ((hMask n).1.comp hk)).mul
      ((hAnn.1 n).comp contDiff_snd)
  · intro R
    apply closure_minimal _ isClosed_Icc
    exact fun w hw => hAnn.2 (subset_tsupport _ (fun hz => hw (by
      change (w^m/k (R,w))*manuscriptLatitudeCapMask (k (R,w))*
        manuscriptCapDyadicAnnularCutoff w=0
      rw [hz,mul_zero])))
  · intro R w hw
    have hSq := pow_le_pow_left₀ (abs_nonneg (R*w)) hw 2
    rw [sq_abs] at hSq
    have hFloor : 2*(1/8:ℝ)≤1-(R*w)^2 := by linarith only [hSq]
    change (w^m/k (R,w))*manuscriptLatitudeCapMask (k (R,w))*
      manuscriptCapDyadicAnnularCutoff w=_
    rw [show k (R,w)=Real.sqrt (1-(R*w)^2) by
      change Real.sqrt (manuscriptPositiveSmoothFloor (1/8) (1-(R*w)^2))=_
      rw [hEq _ hFloor]]

end TuranConvex
