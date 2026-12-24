module

public import TuranConvex.ActualLocalAsymptoticCriterion
public import TuranConvex.CreasedTipCoefficient
public import TuranConvex.SymmetricVPolytope
import all TuranConvex.SymmetricVPolytope
import Mathlib.Tactic.NormNum

/-! # Section 5: conditional assembly from the actual creased window to density -/

public section

open MeasureTheory
open scoped Pointwise

namespace TuranConvex

/-- The precise model still required of the literal creased construction.
Its points, coefficients, amplitudes, arguments and frequency shift are
fixed by the proved geometry and algebra, not chosen existentially. -/
def CreasedTipPhysicalWindow {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d)
    (κ a : ℝ) (K : SymmetricBody d) (zUpper : Fin 3 → ℝ) : Prop :=
  let c := creaseUpperTipCoefficient Φ b v h κ a zUpper
  BoundedWindowModel (K.1 : Set (Ambient d))
    (fun i ↦ creaseSectionPoint b v h a i (zUpper i))
    (fun i ↦ 2 * ‖c i‖) (fun i ↦ -(c i).arg) (b v) (d : ℝ)

/-- Precisely the still-pending analytic input, only for the genuine
polynomial-crease data used by the constructive Hausdorff approximation. -/
def AllCreasedTipPhysicalWindows (d : ℕ) : Prop :=
  ∀ (K : SymmetricBody d) (M : ℕ) (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (ε : ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (zLower zUpper : Fin 3 → ℝ),
    0 < k → 0 < ε →
    CreasedSixTipSections (symmetricStripPolynomial ell k ε) b v h κ a K zLower zUpper →
    CreasedTipPhysicalWindow (symmetricStripPolynomial ell k ε) b v h κ a K zUpper

/-- Actual strict gain from a literal creased body and its B4-coefficient
bounded-window model. The physical Fourier estimate is a hypothesis. -/
theorem creased_body_strict_gain_of_physical_window {d M : ℕ} (hd : 2 ≤ d)
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (ε : ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections (symmetricStripPolynomial ell k ε) b v h κ a K zLower zUpper)
    (hmodel : CreasedTipPhysicalWindow (symmetricStripPolynomial ell k ε) b v h κ a K zUpper) :
    (volume (K.1 : Set (Ambient d))).toReal <
      turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))) := by
  let Φ := symmetricStripPolynomial ell k ε
  let p : Fin 3 → Ambient d := fun i ↦ creaseSectionPoint b v h a i (zUpper i)
  let c := creaseUpperTipCoefficient Φ b v h κ a zUpper
  have hAmp (i : Fin 3) : (2 * ‖c i‖ : ℝ) ≠ 0 := by
    have hc : c i ≠ 0 := creaseUpperTipCoefficient_ne_zero Φ b v h κ a K zLower zUpper hs i
    exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hc)
  have hα : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact local_asymptotic_criterion K p (fun i ↦ 2 * ‖c i‖) (fun i ↦ -(c i).arg)
    0 1 (by decide) hs.upper_frontier hAmp hs.upper_separated hs.mixed_interior hs.close_pair
    (b v) (b.orthonormal.norm_eq_one v) d hα hmodel

/-- Genuine Hausdorff approximation gives density, conditional on the
actual model for the certified crease witnesses, not on arbitrary bodies. -/
theorem dense_turanStrictLocus_of_creased_physical_windows {d : ℕ} (hd : 2 ≤ d)
    (hWindows : AllCreasedTipPhysicalWindows d) :
    Dense (turanStrictLocus d) := by
  apply Metric.dense_iff.mpr
  intro L r hr
  obtain ⟨K,M,ell,k,ε,b,v,h,κ,a,zLower,zUpper,hk,hε,_,hNear,hs⟩ :=
    exists_creased_six_tip_body_near hd L r hr
  have hmodel := hWindows K M ell k ε b v h κ a zLower zUpper hk hε hs
  exact ⟨K,Metric.mem_ball.mpr hNear,
    creased_body_strict_gain_of_physical_window hd ell k ε b v h κ a K zLower zUpper hs hmodel⟩

/-- The exact manuscript locus is open unconditionally; the density part
still consumes the actual physical upper-tip model, not an analytic proxy. -/
theorem isOpen_dense_turanStrictLocus_of_creased_physical_windows {d : ℕ} (hd : 2 ≤ d)
    (hWindows : AllCreasedTipPhysicalWindows d) :
    IsOpen (turanStrictLocus d) ∧ Dense (turanStrictLocus d) := by
  exact ⟨isOpen_turan_strict_locus d, dense_turanStrictLocus_of_creased_physical_windows hd hWindows⟩

end TuranConvex
