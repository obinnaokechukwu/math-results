module

public import TuranConvex.ManuscriptActualPeriodicSupportArea
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Set Metric MeasureTheory

namespace TuranConvex

/-- The exact periodic support-function oval in the manuscript,
h_s(θ)=1+s cos(4θ), on the entire prescribed |s|<1/15 interval.
Its curvature radius is strictly positive, its literal half-plane
body is compact convex centrally symmetric with interior, and its
actual two-dimensional Lebesgue area is π(1−15s²/2). -/
public theorem manuscript_actual_fourfold_oval_support_area
    (s : ℝ) (hs : |s|<1/15) :
    let h := fun t : ℝ => 1+s*Real.cos (4*t)
    let hp := fun t : ℝ => -4*s*Real.sin (4*t)
    let hpp := fun t : ℝ => -16*s*Real.cos (4*t)
    let K := {z : ℝ×ℝ | ∀ φ : ℝ, z.1*Real.cos φ+z.2*Real.sin φ≤h φ}
    (∀ t : ℝ, HasDerivAt h (hp t) t) ∧
      (∀ t : ℝ, HasDerivAt hp (hpp t) t) ∧
      (∀ t : ℝ, 0<h t+hpp t) ∧
      IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (∀ z∈K, -z∈K) ∧
      (∀ t : ℝ, sSup ((fun z : ℝ×ℝ => z.1*Real.cos t+z.2*Real.sin t) '' K)=h t) ∧
      (volume : Measure (ℝ×ℝ)).real K=Real.pi*(1-15*s^2/2) := by
  intro h hp hpp K
  have hArg (c t : ℝ) : HasDerivAt (fun u : ℝ => c*u) c t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul c
  have hD (t : ℝ) : HasDerivAt h (hp t) t := by
    convert (((Real.hasDerivAt_cos (4*t)).comp t (hArg 4 t)).const_mul s).const_add 1 using 1
    · funext x
      rfl
    · change -4*s*Real.sin (4*t)=s*(-Real.sin (4*t)*4)
      ring
  have hpD (t : ℝ) : HasDerivAt hp (hpp t) t := by
    convert ((Real.hasDerivAt_sin (4*t)).comp t (hArg 4 t)).const_mul (-4*s) using 1
    · funext x
      rfl
    · change -16*s*Real.cos (4*t)= -4*s*(Real.cos (4*t)*4)
      ring
  have hppC : Continuous hpp := by
    change Continuous (fun t : ℝ => -16*s*Real.cos (4*t))
    fun_prop
  have hPer : Function.Periodic h (2*Real.pi) := by
    intro t
    dsimp only [h]
    rw [show 4*(t+2*Real.pi)=4*t+(4:ℕ)*(2*Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have hpPer : Function.Periodic hp (2*Real.pi) := by
    intro t
    dsimp only [hp]
    rw [show 4*(t+2*Real.pi)=4*t+(4:ℕ)*(2*Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  have hAbs (t : ℝ) : |s*Real.cos (4*t)|≤|s| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg s)).trans_eq (mul_one _)
  have hR (t : ℝ) : 0<h t+hpp t := by
    have H := (le_abs_self (s*Real.cos (4*t))).trans (hAbs t)
    dsimp only [h,hpp]
    linarith only [H,hs]
  have hLower (t : ℝ) : 1-|s|≤h t := by
    have H := (abs_le.mp (hAbs t)).1
    dsimp only [h]
    linarith only [H]
  obtain ⟨hK,hConv,hSupport,hArea⟩ :=
    manuscript_actual_periodic_support_area h hp hpp hD hpD hppC hPer hpPer hR
  have hBall : ball (0:ℝ×ℝ) (1/4:ℝ)⊆K := by
    intro z hz φ
    have hN : ‖z‖<1/4 := by simpa only [mem_ball,dist_zero_right] using hz
    have hx : |z.1|<1/4 := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hN
      exact (le_max_left _ _).trans_lt hN
    have hy : |z.2|<1/4 := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hN
      exact (le_max_right _ _).trans_lt hN
    have hxφ : z.1*Real.cos φ≤|z.1| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg _)).trans_eq (mul_one _))
    have hyφ : z.2*Real.sin φ≤|z.2| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) (abs_nonneg _)).trans_eq (mul_one _))
    linarith only [hx,hy,hxφ,hyφ,hLower φ,hs]
  have hInterior : (interior K).Nonempty :=
    ⟨0,interior_maximal hBall isOpen_ball (mem_ball_self (by norm_num))⟩
  have hπPer : Function.Periodic h Real.pi := by
    intro t
    dsimp only [h]
    rw [show 4*(t+Real.pi)=4*t+(2:ℕ)*(2*Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have hSym (z : ℝ×ℝ) (hz : z∈K) : -z∈K := by
    intro t
    have H := hz (t+Real.pi)
    rw [Real.cos_add_pi,Real.sin_add_pi,hπPer t] at H
    change (-z.1)*Real.cos t+(-z.2)*Real.sin t≤h t
    simpa only [mul_neg,neg_mul] using H
  refine ⟨hD,hpD,hR,hK,hConv,hInterior,hSym,hSupport,?_⟩
  let F := fun t : ℝ => (1-15*s^2/2)*t-(14*s/4)*Real.sin (4*t)
    -(15*s^2/16)*Real.sin (8*t)
  have hPrim (t : ℝ) : HasDerivAt F (h t*(h t+hpp t)) t := by
    convert (((hasDerivAt_id t).const_mul (1-15*s^2/2)).sub
      (((Real.hasDerivAt_sin (4*t)).comp t (hArg 4 t)).const_mul (14*s/4))).sub
        (((Real.hasDerivAt_sin (8*t)).comp t (hArg 8 t)).const_mul (15*s^2/16)) using 1
    · funext x
      rfl
    · change (1+s*Real.cos (4*t))*((1+s*Real.cos (4*t))+(-16*s*Real.cos (4*t)))=
        ((1-15*s^2/2)*1-(14*s/4)*(Real.cos (4*t)*4))-
          (15*s^2/16)*(Real.cos (8*t)*8)
      rw [show 8*t=2*(4*t) by ring,Real.cos_two_mul]
      ring
  have hIntC : Continuous (fun t : ℝ => h t*(h t+hpp t)) := by
    change Continuous (fun t : ℝ => (1+s*Real.cos (4*t))*
      ((1+s*Real.cos (4*t))+(-16*s*Real.cos (4*t))))
    fun_prop
  have hInt : (∫ t in (0:ℝ)..(2*Real.pi),h t*(h t+hpp t))=
      2*Real.pi*(1-15*s^2/2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hPrim t)
      (hIntC.intervalIntegrable _ _)]
    dsimp only [F]
    rw [show 4*(2*Real.pi)=8*Real.pi by ring,
      show 8*(2*Real.pi)=16*Real.pi by ring,
      show Real.sin (8*Real.pi)=0 from Real.sin_nat_mul_pi 8,
      show Real.sin (16*Real.pi)=0 from Real.sin_nat_mul_pi 16]
    simp only [mul_zero,Real.sin_zero,sub_zero]
    ring
  rw [hArea,hInt]
  ring

end TuranConvex
