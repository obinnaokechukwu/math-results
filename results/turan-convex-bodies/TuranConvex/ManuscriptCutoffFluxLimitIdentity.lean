module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- Exact passage from the true cutoff flux identities to the
boundary identity. Both errors are uniform linear errors at the
same cutoff radius ε; no abstract trace theorem is required. -/
public theorem manuscript_cutoff_flux_limit_identity
    (a I J : ℂ) (Iε Jε : ℝ → ℂ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → a*Iε ε=Jε ε ∧
      ‖Iε ε-I‖≤B*ε ∧ ‖Jε ε-J‖≤C*ε) :
    a*I=J := by
  let K := ‖a‖*B+C
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (norm_nonneg _) hB) hC
  have hm (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) : ‖a*I-J‖≤K*ε := by
    obtain ⟨he,hI,hJ⟩ := h ε hε hε₁
    have hD : a*I-J = a*(I-Iε ε)+(Jε ε-J) := by rw [← he]; ring
    calc
      _ ≤ ‖a*(I-Iε ε)‖+‖Jε ε-J‖ := by rw [hD]; exact norm_add_le _ _
      _ ≤ ‖a‖*(B*ε)+C*ε := by
        rw [norm_mul,norm_sub_rev]
        exact add_le_add (mul_le_mul_of_nonneg_left hI (norm_nonneg _)) hJ
      _ = _ := by dsimp [K]; ring
  by_contra hne
  let D := ‖a*I-J‖
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hK₁ : 0 < K+1 := by linarith only [hK]
  let ε := min (1/2 : ℝ) (D/(2*(K+1)))
  have hε : 0 < ε := lt_min (by linarith) (div_pos hD (mul_pos zero_lt_two hK₁))
  have hε₁ : ε < 1 := (min_le_left _ _).trans_lt (by linarith)
  have hQ : ε ≤ D/(2*(K+1)) := min_le_right _ _
  have hQ' : ε*(2*(K+1)) ≤ D := (le_div_iff₀ (mul_pos zero_lt_two hK₁)).mp hQ
  have hM : D ≤ K*ε := hm ε hε hε₁
  have hPos : 0 < K*ε+2*ε := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg hK hε.le) (mul_pos zero_lt_two hε)
  have hQ'' : 2*(K*ε)+2*ε ≤ D := by
    calc
      _ = ε*(2*(K+1)) := by ring
      _ ≤ _ := hQ'
  linarith only [hQ'',hM,hPos]

end TuranConvex
