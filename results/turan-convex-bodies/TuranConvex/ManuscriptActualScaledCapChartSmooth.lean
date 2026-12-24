module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TuranConvex.ManuscriptPositiveSmoothFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped ContDiff
namespace TuranConvex

/-- The genuine scaled cap angular coordinate, extended smoothly
through zero annular scale for every angular frame in the compact
envelope. It is the literal signed actual chart wherever the
physical annular cutoff is supported. -/
public theorem manuscript_actual_scaled_cap_chart_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    let V := ℝ × E × E × ℝ × ℝ
    ∃ W : V → E, (∀ n : ℕ, ContDiff ℝ n W) ∧
      ∀ (s : ℝ) (θ η : E) (R w : ℝ), |R*w|≤3/4 →
        W (s,θ,η,R,w)=(ε*Real.sqrt (1-(R*w)^2)) • θ+(R*w) • η := by
  intro V
  let θ := fun u : V => u.2.1
  let η := fun u : V => u.2.2.1
  let r := fun u : V => u.2.2.2.1*u.2.2.2.2
  let k := fun u : V => Real.sqrt (manuscriptPositiveSmoothFloor (1/8) (1-(r u)^2))
  let W := fun u : V => (ε*k u) • θ u+r u • η u
  obtain ⟨hPos,hEq,hSm⟩ := manuscript_positive_smooth_floor_data (1/8)
    (by norm_num : (0:ℝ)<1/8)
  refine ⟨W,?_,?_⟩
  · intro n
    have hθ : ContDiff ℝ n θ := contDiff_fst.comp contDiff_snd
    have hη : ContDiff ℝ n η := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hR : ContDiff ℝ n (fun u : V => u.2.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hw : ContDiff ℝ n (fun u : V => u.2.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hr : ContDiff ℝ n r := hR.mul hw
    have hk : ContDiff ℝ n k := ((hSm n).comp (contDiff_const.sub (hr.pow 2))).sqrt
      (fun u => (hPos (1-(r u)^2)).ne')
    exact ((contDiff_const.mul hk).smul hθ).add (hr.smul hη)
  · intro s th et R w hR
    have hSq := pow_le_pow_left₀ (abs_nonneg (R*w)) hR 2
    rw [sq_abs] at hSq
    change (ε*Real.sqrt (manuscriptPositiveSmoothFloor (1/8) (1-(R*w)^2))) • th+
      (R*w) • et=_
    rw [hEq _ (by linarith only [hSq])]

end TuranConvex
