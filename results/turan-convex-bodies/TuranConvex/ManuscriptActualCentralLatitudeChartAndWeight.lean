module

public import TuranConvex.ManuscriptScaledCapRadialWeightRow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TuranConvex.ManuscriptPositiveSmoothFloor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Set
open scoped ContDiff
namespace TuranConvex

/-- Smooth actual central latitude coordinate and exact real
central area/mask weight. The protected denominator agrees on an
open margin around the entire closed mask support. -/
public theorem manuscript_actual_central_latitude_chart_and_weight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    let U := ℝ × E × E × ℝ
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    ∃ A : U → E, ∃ W : ℝ → ℝ,
      (∀ n : ℕ, ContDiff ℝ n A ∧ ContDiff ℝ n W) ∧
      tsupport W⊆Icc (-7/8:ℝ) (7/8) ∧
      ∀ (s : ℝ) (θ η : E) (y : ℝ), |y|≤9/10 →
        A (s,θ,η,y)=y • θ+k y • η ∧
        W y=(k y)^m/k y*manuscriptLatitudeCentralMask y := by
  intro U k
  let K := fun y : ℝ => Real.sqrt (manuscriptPositiveSmoothFloor (1/16) (1-y^2))
  let A := fun v : U => v.2.2.2 • v.2.1+K v.2.2.2 • v.2.2.1
  let W := fun y : ℝ => (K y)^m/K y*manuscriptLatitudeCentralMask y
  obtain ⟨hPos,hEq,hSm⟩ := manuscript_positive_smooth_floor_data (1/16)
    (by norm_num : (0:ℝ)<1/16)
  have hData := manuscript_latitude_physical_masks_data
  refine ⟨A,W,?_,?_,?_⟩
  · intro n
    have hK : ContDiff ℝ n K := ((hSm n).comp
      (contDiff_const.sub (contDiff_id.pow 2))).sqrt (fun y => (hPos _).ne')
    have hKpos (y : ℝ) : 0<K y := Real.sqrt_pos.mpr (hPos _)
    have hθ : ContDiff ℝ n (fun v : U => v.2.1) := contDiff_fst.comp contDiff_snd
    have hη : ContDiff ℝ n (fun v : U => v.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hy : ContDiff ℝ n (fun v : U => v.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    exact ⟨(hy.smul hθ).add ((hK.comp hy).smul hη),
      ((hK.pow m).div hK (fun y => (hKpos y).ne')).mul (hData.2.2.2.1 n).2⟩
  · apply closure_minimal _ isClosed_Icc
    intro y hy
    apply hData.2.2.2.2
    apply subset_tsupport
    intro hz
    apply hy
    change (K y)^m/K y*manuscriptLatitudeCentralMask y=0
    rw [hz,mul_zero]
  · intro s θ η y hy
    have hs := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hs
    have hE : K y=k y := by
      change Real.sqrt (manuscriptPositiveSmoothFloor (1/16) (1-y^2))=_
      rw [hEq _ (by linarith only [hs])]
    exact ⟨by simp only [A,hE],by simp only [W,hE]⟩

end TuranConvex
