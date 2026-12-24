module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Metric

namespace TuranConvex

/-- The literal normal-coordinate curve of a twice differentiable
periodic support function. Its derivative is the radius of curvature
times the unit tangent; the actual supporting inequalities hold for
all real normal angles, not only a selected branch. -/
public theorem manuscript_periodic_support_normal_curve
    (h hp hpp : ℝ → ℝ)
    (hD : ∀ t : ℝ, HasDerivAt h (hp t) t)
    (hpD : ∀ t : ℝ, HasDerivAt hp (hpp t) t)
    (hPer : Function.Periodic h (2*Real.pi))
    (hpPer : Function.Periodic hp (2*Real.pi))
    (hR : ∀ t : ℝ, 0<h t+hpp t) :
    let r := fun t : ℝ => h t+hpp t
    let X := fun t : ℝ => h t*Real.cos t-hp t*Real.sin t
    let Y := fun t : ℝ => h t*Real.sin t+hp t*Real.cos t
    (∀ t : ℝ, HasDerivAt X (-(r t*Real.sin t)) t) ∧
    (∀ t : ℝ, HasDerivAt Y (r t*Real.cos t) t) ∧
    Function.Periodic X (2*Real.pi) ∧ Function.Periodic Y (2*Real.pi) ∧
    (∀ t : ℝ, X t*Real.cos t+Y t*Real.sin t=h t) ∧
    (∀ t φ : ℝ, X t*Real.cos φ+Y t*Real.sin φ≤h φ) := by
  intro r X Y
  have hX (t : ℝ) : HasDerivAt X (-(r t*Real.sin t)) t := by
    convert ((hD t).mul (Real.hasDerivAt_cos t)).sub
      ((hpD t).mul (Real.hasDerivAt_sin t)) using 1
    dsimp only [r]
    ring
  have hY (t : ℝ) : HasDerivAt Y (r t*Real.cos t) t := by
    convert ((hD t).mul (Real.hasDerivAt_sin t)).add
      ((hpD t).mul (Real.hasDerivAt_cos t)) using 1
    dsimp only [r]
    ring
  have hXP : Function.Periodic X (2*Real.pi) := by
    intro t
    dsimp only [X]
    rw [hPer t,hpPer t,Real.cos_periodic t,Real.sin_periodic t]
  have hYP : Function.Periodic Y (2*Real.pi) := by
    intro t
    dsimp only [Y]
    rw [hPer t,hpPer t,Real.sin_periodic t,Real.cos_periodic t]
  have hOwn (t : ℝ) : X t*Real.cos t+Y t*Real.sin t=h t := by
    calc
      _ = h t*(Real.sin t^2+Real.cos t^2) := by dsimp only [X,Y]; ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
  refine ⟨hX,hY,hXP,hYP,hOwn,?_⟩
  intro t φ
  let f := fun u : ℝ => X u*Real.cos φ+Y u*Real.sin φ
  have hf (u : ℝ) : HasDerivAt f (r u*Real.sin (φ-u)) u := by
    convert ((hX u).mul_const (Real.cos φ)).add
      ((hY u).mul_const (Real.sin φ)) using 1
    rw [Real.sin_sub]
    ring
  have hfD : Differentiable ℝ f := fun u => (hf u).differentiableAt
  have hfP : Function.Periodic f (2*Real.pi) := by
    intro u
    dsimp only [f]
    rw [hXP u,hYP u]
  have hm : MonotoneOn f (Icc (φ-Real.pi) φ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hfD.continuous.continuousOn
      hfD.differentiableOn
    intro u hu
    have h' := interior_subset hu
    rw [(hf u).deriv]
    exact mul_nonneg (hR u).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [h'.2]) (by linarith only [h'.1]))
  have ha : AntitoneOn f (Icc φ (φ+Real.pi)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hfD.continuous.continuousOn
      hfD.differentiableOn
    intro u hu
    have h' := interior_subset hu
    rw [(hf u).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (hR u).le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith only [h'.1]) (by linarith only [h'.2]))
  have hPeriod : 0<2*Real.pi := mul_pos zero_lt_two Real.pi_pos
  let u := toIcoMod hPeriod (φ-Real.pi) t
  have hu₀ := toIcoMod_mem_Ico hPeriod (φ-Real.pi) t
  have hu : u∈Icc (φ-Real.pi) (φ+Real.pi) :=
    ⟨hu₀.1,by linarith only [hu₀.2]⟩
  let n := toIcoDiv hPeriod (φ-Real.pi) t
  have htu : u+n • (2*Real.pi)=t :=
    toIcoMod_add_toIcoDiv_zsmul hPeriod (φ-Real.pi) t
  have hft : f t=f u := (congrArg f htu.symm).trans ((hfP.zsmul n) u)
  have hfu : f u≤f φ := by
    by_cases hside : u≤φ
    · exact hm ⟨hu.1,hside⟩ ⟨by linarith only [Real.pi_pos],le_rfl⟩ hside
    · have hside' := le_of_not_ge hside
      exact ha ⟨le_rfl,by linarith only [Real.pi_pos]⟩ ⟨hside',hu.2⟩ hside'
  change f t≤h φ
  rw [hft,← hOwn φ]
  exact hfu

end TuranConvex
