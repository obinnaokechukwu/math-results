module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TuranConvex.ManuscriptBoasKacLeftAffineMeshError

open Set Filter
open scoped BigOperators Topology

namespace TuranConvex

public theorem manuscript_boaskac_original_two_sided_mesh_integral_limit
    (F : ℝ → ℂ) (hF : Continuous F) :
    Tendsto (fun m : ℕ =>
      let δ : ℝ := 2 / (m+1 : ℝ)
      (δ : ℂ) * ∑ j ∈ Finset.range (2*(m+1)), F (-2 + (j : ℝ)*δ))
      atTop (𝓝 (∫ x in (-2 : ℝ)..2, F x)) := by
  let δ (m : ℕ) : ℝ := 2/(m+1 : ℝ)
  let D (m : ℕ) := 2*(m+1)
  have hp (m : ℕ) : 0 < (m+1 : ℝ) := by positivity
  have hd (m : ℕ) : 0 < δ m := div_pos zero_lt_two (hp m)
  have hδ : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
    have H : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
    have T : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [δ, mul_one_div, mul_zero] using H.mul T
  have hFour (m : ℕ) : (D m : ℝ)*δ m = 4 := by
    change ((2*(m+1) : ℕ) : ℝ) * (2/(m+1 : ℝ)) = 4
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_assoc,
      mul_div_cancel₀ _ (hp m).ne']
    norm_num
  have hC : UniformContinuousOn F (Icc (-2 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨ρ,hρ,hUC⟩ := Metric.uniformContinuousOn_iff.mp hC (ε/8) (by positivity)
  filter_upwards [hδ.eventually (gt_mem_nhds hρ)] with m hm
  let b (j : ℕ) : ℝ := -2 + (j : ℝ)*δ m
  have hApprox : ∀ j < D m, ∀ x ∈ Ioc (b j) (b (j+1)),
      ‖F (b j) - F x‖ ≤ ε/8 := by
    intro j hj x hx
    have hlo : -2 ≤ b j := by
      dsimp only [b]
      linarith only [mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ)) (hd m).le]
    have hhi : b (j+1) ≤ 2 := by
      have hij : ((j+1 : ℕ) : ℝ) ≤ (D m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      dsimp only [b]
      linarith only [mul_le_mul_of_nonneg_right hij (hd m).le, hFour m]
    have hLen : b (j+1) - b j = δ m := by
      dsimp only [b]
      rw [Nat.cast_add,Nat.cast_one]
      ring
    have hxI : x ∈ Icc (-2 : ℝ) 2 := ⟨hlo.trans hx.1.le,hx.2.trans hhi⟩
    have hbI : b j ∈ Icc (-2 : ℝ) 2 := ⟨hlo,hx.1.le.trans hxI.2⟩
    have hDist : dist (b j) x < ρ := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      exact (sub_le_sub_right hx.2 _).trans_lt (hLen.symm ▸ hm)
    have hStrict : ‖F (b j) - F x‖ < ε/8 := by
      simpa only [dist_eq_norm] using hUC (b j) hbI x hxI hDist
    exact hStrict.le
  have H := manuscript_boaskac_left_affine_mesh_integral_error
    (D m) (-2) (δ m) (ε/8) (hd m).le F hF hApprox
  have hEnd : (-2 : ℝ) + (D m : ℝ)*δ m = 2 := by rw [hFour m]; norm_num
  rw [hEnd] at H
  rw [dist_eq_norm]
  exact H.trans_lt (by calc
    (D m : ℝ) * (ε/8*δ m) = ε/8 * ((D m : ℝ)*δ m) := by ring
    _ = ε/2 := by rw [hFour]; ring
    _ < ε := half_lt_self hε)

end TuranConvex
