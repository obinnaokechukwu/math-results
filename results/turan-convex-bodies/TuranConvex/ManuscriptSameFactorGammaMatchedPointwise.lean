module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptLiteralLineMatchedTaylorErrorBound
import TuranConvex.ManuscriptEvenWeightedResidualLineMass
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pointwise_same_factor_Gamma_and_matched_jets
    (F a ψ w : ℝ → ℂ) (N : ℕ) (η M C : ℝ) (hC : 1 ≤ C)
    (hψ : AnalyticAt ℝ ψ 0) (h0 : ψ 0 = 1)
    (hu : AnalyticAt ℝ (fun t => a t - ψ t) 0)
    (hR : AnalyticAt ℝ (fun t => F t - (a t)^2 + (a t - ψ t)^2) 0)
    (hU : ∀ n, ‖iteratedDeriv n (fun t => a t - ψ t) 0‖ ≤ Real.sqrt η)
    (hRJ : ∀ n, ‖iteratedDeriv n (fun t => F t - (a t)^2 + (a t - ψ t)^2) 0‖ ≤ 4^n * M)
    (hψJ : ∀ n ≤ N, ‖iteratedDeriv n (fun t : ℝ => (ψ t)⁻¹) 0‖ ≤ C^n) :
    let u := fun t => a t - ψ t
    let Z := fun t => (F t - (ψ t)^2)/(2*ψ t)
    let Γ := (Finset.range (N+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n => ‖iteratedDeriv n Z 0‖)
    let B := ‖(2 : ℂ)⁻¹‖ * ((4+C)^N*M)
    (∀ n ≤ N, iteratedDeriv n w 0 = iteratedDeriv n Z 0) →
    Γ ≤ Real.sqrt η + B ∧ ∀ n ≤ N, ‖iteratedDeriv n u 0-iteratedDeriv n w 0‖ ≤ B := by
  intro u Z Γ B hw
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hBase : 1 ≤ 4+C :=
    hC.trans (le_add_of_nonneg_left (show (0 : ℝ) ≤ 4 from by positivity))
  have hM : 0 ≤ M := (norm_nonneg _).trans (by
    simpa only [pow_zero,one_mul] using hRJ 0)
  have hDiff (n : ℕ) (hn : n ≤ N) :
      ‖iteratedDeriv n u 0 - iteratedDeriv n Z 0‖ ≤ B := by
    have H := manuscript_literal_line_matched_Taylor_error_bound
      F a ψ Z hψ h0 hu hR M C hC0 n (fun i _ => hRJ i)
      (fun i hi => hψJ i (hi.trans hn)) rfl
    exact H.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase hn) hM) (norm_nonneg _))
  constructor
  · apply Finset.sup'_le
    intro n hn
    have hn' : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    calc
      _ = ‖(iteratedDeriv n Z 0 - iteratedDeriv n u 0) + iteratedDeriv n u 0‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖iteratedDeriv n Z 0 - iteratedDeriv n u 0‖ + ‖iteratedDeriv n u 0‖ := norm_add_le _ _
      _ ≤ B + Real.sqrt η := add_le_add (by rw [norm_sub_rev]; exact hDiff n hn') (hU n)
      _ = _ := add_comm _ _
  · intro n hn
    rw [hw n hn]
    exact hDiff n hn

public theorem manuscript_even_residual_jet_mass_normalization
    (d N : ℕ) (b : ℝ) (hb : 0 < b) (a δ : ℝ) (R : ℝ → ℂ) (hRe : Function.Even R) :
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let J := ∫ t in Ioi (0 : ℝ), t^d * ‖R t‖
    let η := (b*κ) * (((↑(d+1) : ℝ)*b) * J)
    let Λ := (b*κ) * ((↑(d+1) : ℝ)*b)
    let C := (↑(N+1) : ℝ)*2^N + 1
    let W := ∫ t : ℝ, |t|^d * ‖R t‖
    let M := a * ((2/δ^d)*W)
    let KJet := ‖(2 : ℂ)⁻¹‖ * ((4+C)^N * (a * ((2/δ^d)*(2/Λ))))
    1 ≤ C ∧ ‖(2 : ℂ)⁻¹‖ * ((4+C)^N * M) = KJet * η := by
  intro κ J η Λ C W M KJet
  have hκ : 0 < κ := inv_pos.mpr (pow_pos (mul_pos zero_lt_two Real.pi_pos) _)
  have hdn : 0 < (↑(d+1) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hΛ : 0 < Λ := mul_pos (mul_pos hb hκ) (mul_pos hdn hb)
  have hMass : W = (2/Λ)*η := by
    have hW : W = 2*J := manuscript_even_weighted_residual_line_mass d R hRe
    have hη : η = Λ*J := by
      change (b*κ) * (((↑(d+1) : ℝ)*b) * J) = ((b*κ)*((↑(d+1) : ℝ)*b))*J
      simp only [mul_assoc]
    rw [hW,hη,div_eq_mul_inv,mul_assoc (2:ℝ),← mul_assoc Λ⁻¹ Λ,
      inv_mul_cancel₀ hΛ.ne',one_mul]
  constructor
  · change 1 ≤ (↑(N+1) : ℝ)*2^N + 1
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))
  · change ‖(2 : ℂ)⁻¹‖ * ((4+C)^N * (a * ((2/δ^d)*W))) = KJet * η
    rw [hMass]
    change _ = (‖(2 : ℂ)⁻¹‖ * ((4+C)^N * (a * ((2/δ^d)*(2/Λ))))) * η
    ring

end TuranConvex
