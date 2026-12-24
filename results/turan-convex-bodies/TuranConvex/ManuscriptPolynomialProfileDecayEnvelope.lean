module
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory Set

namespace TuranConvex

/-- The actual squared profile-decay majorant in Claim 2 is integrable.
After the literal Haar polar change, the radial factor is bounded by
(1+t)⁻². That integrability is paid by the reciprocal change of variables
on the positive real axis, not supplied as a separate hypothesis. -/
public theorem manuscript_polynomial_profile_decay_envelope (d : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin (d+1)) => ((1+‖ξ‖)^(d+2))⁻¹) := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let g : ℝ → ℝ := fun t => ((1+t)^(d+2))⁻¹
  let a : ℝ → ℝ := fun t => (1+t)⁻¹
  let a' : ℝ → ℝ := fun t => -1/(1+t)^2
  let I := Ioi (0:ℝ)
  have hA (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt a (a' t) I t := by
    have ht' : (0:ℝ) < t := ht
    have ht₁ : 0 < 1+t := by linarith only [ht']
    have hLin : HasDerivAt (fun x : ℝ => 1+x) 1 t := by
      exact (hasDerivAt_id t).const_add 1
    exact (hLin.inv ht₁.ne').hasDerivWithinAt
  have hInj : InjOn a I := by
    intro x _ y _ hxy
    have he := congrArg (fun z : ℝ => z⁻¹) hxy
    change ((1+x)⁻¹)⁻¹ = ((1+y)⁻¹)⁻¹ at he
    simpa only [inv_inv,add_left_cancel_iff] using he
  have hImage : a '' I ⊆ Icc (0:ℝ) 1 := by
    rintro z ⟨t,ht,rfl⟩
    have hp : (0:ℝ) < t := ht
    refine ⟨inv_nonneg.mpr (by linarith only [hp]),?_⟩
    change ((1:ℝ)+t)⁻¹ ≤ 1
    rw [← one_div]
    exact (div_le_iff₀ (by linarith only [hp])).2 (by linarith only [hp])
  have hConst : IntegrableOn (fun _ : ℝ => (1:ℝ)) (a '' I) :=
    (integrableOn_const (s := Icc (0:ℝ) 1) measure_Icc_lt_top.ne).mono_set hImage
  have hRecip := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := I) measurableSet_Ioi hA hInj (fun _ : ℝ => (1:ℝ))).1 hConst
  have hTail : IntegrableOn (fun t : ℝ => ((1+t)^2)⁻¹) I := by
    unfold a' at hRecip
    have hAbs (t : ℝ) : |(1+t)^2| = (1+t)^2 := abs_of_nonneg (sq_nonneg (1+t))
    simpa only [smul_eq_mul,mul_one,abs_div,abs_neg,abs_one,hAbs,one_div] using hRecip
  apply (integrable_fun_norm_addHaar (volume : Measure E) (f := g)).2
  rw [finrank_euclideanSpace_fin,Nat.add_sub_cancel]
  refine hTail.mono_nonneg ?_ ?_ ?_
  · have hg : Measurable g := ((measurable_const.add measurable_id).pow_const (d+2)).inv
    exact ((measurable_id.pow_const d).mul hg).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : (0:ℝ) < t := ht
    change 0 ≤ t^d * ((1+t)^(d+2))⁻¹
    exact mul_nonneg (pow_nonneg ht'.le _) (inv_nonneg.mpr (pow_nonneg (by linarith only [ht']) _))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : (0:ℝ) < t := ht
    have hBase : 0 < 1+t := by linarith only [ht']
    change t^d * ((1+t)^(d+2))⁻¹ ≤ ((1+t)^2)⁻¹
    calc
      _ ≤ (1+t)^d * ((1+t)^(d+2))⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht'.le (le_add_of_nonneg_left zero_le_one) _)
          (inv_nonneg.mpr (pow_nonneg hBase.le _))
      _ = _ := by
        rw [pow_add]
        field_simp [hBase.ne']

end TuranConvex
