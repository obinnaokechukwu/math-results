module

public import TuranConvex.ManuscriptScaledCapRadialWeightRow
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptCentralLatitudeInteriorRadiusLower
import Mathlib.Tactic.NormNum

open Set
namespace TuranConvex

/-- Exact central-mask clamp from the original spherical latitude row.
The actual pulled-back continuous function is left as a generic input. -/
public theorem manuscript_central_latitude_masked_row_continuous
    {S : Type*} [TopologicalSpace S] (n : ℕ)
    (g : S × ℝ → ℂ) (hg : Continuous g) :
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    Continuous (fun v : S × ℝ =>
      ((k v.2)^n/k v.2) • (manuscriptLatitudeCentralMask v.2 • g v)) := by
  intro k
  let F := fun v : S × ℝ => ((k v.2)^n/k v.2) •
    (manuscriptLatitudeCentralMask v.2 • g v)
  let kA := fun y : ℝ => max (1/4:ℝ) (k y)
  let F₀ := fun v : S × ℝ => ((k v.2)^n/kA v.2) •
    (manuscriptLatitudeCentralMask v.2 • g v)
  have hData := manuscript_latitude_physical_masks_data
  have hMask : Continuous manuscriptLatitudeCentralMask := (hData.2.2.2.1 0).2.continuous
  have hk : Continuous k := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hkA : Continuous kA := continuous_const.max hk
  have hA : Continuous F₀ :=
    (((hk.comp continuous_snd).pow n).div (hkA.comp continuous_snd)
      (fun r => ne_of_gt ((by norm_num : (0:ℝ)<1/4).trans_le (le_max_left _ _)))).smul
    ((hMask.comp continuous_snd).smul hg)
  have hExact (v : S × ℝ) : F₀ v=F v := by
    by_cases H : v.2∈Icc (-7/8:ℝ) (7/8)
    · have hLo : (1/4:ℝ)≤k v.2 :=
        manuscript_central_latitude_interior_radius_lower v.2 H
      simp only [F₀,F,kA,max_eq_right hLo]
    · have hZ : manuscriptLatitudeCentralMask v.2=0 :=
        image_eq_zero_of_notMem_tsupport (fun ht => H (hData.2.2.2.2 ht))
      simp only [F₀,F,hZ,zero_smul,smul_zero]
  have hEq : F₀=F := funext hExact
  show Continuous F
  rw [← hEq]
  exact hA

end TuranConvex
