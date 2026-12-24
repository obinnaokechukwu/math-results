module
public import TuranConvex.ManuscriptBoasKacWeightedProfileL1
public import Mathlib.Analysis.Complex.Norm
import TuranConvex.ManuscriptActualEvenFactorResidualEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_same_factor_residual_weighted_domain
    (d : ℕ) (F ψ : ℝ → ℝ) (c : ℝ → ℂ)
    (hF : Continuous F) (hψ : Continuous ψ) (hc : Continuous c)
    (hFe : Function.Even F) (hψe : Function.Even ψ)
    (hSq : ∀ t, ‖c t‖^2 = F t)
    (hFw : IntegrableOn (fun t : ℝ => t^d * F t) (Ioi 0))
    (hψw : IntegrableOn (fun t : ℝ => t^d * (ψ t)^2) (Ioi 0)) :
    let a := fun t => ((c t+c (-t))/2).re
    let R := fun t => F t-(a t)^2+(a t-ψ t)^2
    Integrable R ∧ Integrable (fun t : ℝ => |t|^d * R t) ∧
    (∀ t, (a t-ψ t)^2 ≤ R t ∧ R t ≤ 2 * F t + 2 * (ψ t)^2) := by
  intro a R
  have haC : Continuous a := Complex.continuous_re.comp ((hc.add (hc.comp continuous_neg)).div_const (2 : ℂ))
  have hRC : Continuous R := (hF.sub (haC.pow 2)).add ((haC.sub hψ).pow 2)
  have haE : Function.Even a := by
    intro t
    change ((c (-t)+c (-(-t)))/2).re = ((c t+c (-t))/2).re
    rw [neg_neg,add_comm (c (-t))]
  have hRE : Function.Even R := by
    intro t
    change F (-t)-(a (-t))^2+(a (-t)-ψ (-t))^2 = F t-(a t)^2+(a t-ψ t)^2
    rw [hFe,haE,hψe]
  have hBound (t : ℝ) : (a t-ψ t)^2 ≤ R t ∧ R t ≤ 2 * F t + 2 * (ψ t)^2 := by
    have hRight : ‖c (-t)‖^2 = F t := (hSq (-t)).trans (hFe t)
    have hLow : (a t-ψ t)^2 ≤ R t :=
      (manuscript_actual_even_factor_residual_energy_majorizes_discrepancy (c t) (c (-t))
        (F t) (ψ t) (hSq t) hRight).2
    have hA : (a t)^2 ≤ F t := by
      have hLow' : (a t-ψ t)^2 ≤ F t-(a t)^2+(a t-ψ t)^2 := hLow
      linarith only [hLow']
    refine ⟨hLow,?_⟩
    change F t-(a t)^2+(a t-ψ t)^2 ≤ 2 * F t + 2 * (ψ t)^2
    nlinarith [sq_nonneg (a t+ψ t)]
  have hPos (t : ℝ) : 0 ≤ R t := (sq_nonneg _).trans (hBound t).1
  have hMR : IntegrableOn (fun t : ℝ => 2*(t^d*F t)+2*(t^d*(ψ t)^2)) (Ioi 0) :=
    (hFw.const_mul 2).add (hψw.const_mul 2)
  have hRW : IntegrableOn (fun t : ℝ => t^d * R t) (Ioi 0) := by
    refine hMR.mono' ((continuous_id.pow d).mul hRC).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    have hD : 0 ≤ t^d := pow_nonneg (le_of_lt ht) _
    rw [Real.norm_of_nonneg (mul_nonneg hD (hPos t))]
    calc
      t^d * R t ≤ t^d * (2 * F t + 2 * (ψ t)^2) :=
        mul_le_mul_of_nonneg_left (hBound t).2 hD
      _ = 2*(t^d*F t)+2*(t^d*(ψ t)^2) := by ring
  have hAbs : Integrable (fun t : ℝ => |t|^d * R t) := by
    let W := fun t : ℝ => |t|^d * R t
    have hWC : Continuous W := ((continuous_abs.comp continuous_id).pow d).mul hRC
    have hWE : Function.Even W := by
      intro t
      change |-t|^d * R (-t) = |t|^d * R t
      rw [abs_neg,hRE]
    have hWW : IntegrableOn (fun t : ℝ => t^0 * W t) (Ioi 0) := by
      refine IntegrableOn.congr_fun hRW ?_ measurableSet_Ioi
      intro t ht
      change t^d * R t = t^0 * (|t|^d * R t)
      rw [pow_zero,one_mul,abs_of_pos ht]
    exact manuscript_weighted_even_line_integrable 0 W hWC
      (fun t => mul_nonneg (pow_nonneg (abs_nonneg _) _) (hPos t)) hWE hWW
  exact ⟨manuscript_weighted_even_line_integrable d R hRC hPos hRE hRW,hAbs,hBound⟩

end TuranConvex
