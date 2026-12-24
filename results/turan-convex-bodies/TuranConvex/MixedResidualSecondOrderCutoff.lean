module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace TuranConvex

/-- Exact scalar assembly of the three actual mixed residual terms.
This keeps the final analytic binder free of heavy Fourier elaboration.
The square coefficient is Q₀−2L+J with the precise error modulus. -/
public theorem mixed_residual_second_order_cutoff
    (A C U : ℝ→ℝ) (Q₀ L J : ℝ)
    (hEq : ∃ δ>0, ∀ s:ℝ,s≠0→|s|<δ→U s=A s-2*s*C s+s^2*J)
    (hA : ∀ ε>0, ∃ δ>0, ∀ s:ℝ,s≠0→|s|<δ→|A s-s^2*Q₀|≤ε*s^2)
    (hC : ∀ ε>0, ∃ δ>0, ∀ s:ℝ,s≠0→|s|<δ→|C s/s-L|≤ε) :
    ∀ ε>0, ∃ δ>0, ∀ s:ℝ,s≠0→|s|<δ→
      |U s-s^2*(Q₀-2*L+J)|≤ε*s^2 := by
  obtain ⟨δW,hδW,hW⟩ := hEq
  intro ε hε
  obtain ⟨δA,hδA,hAε⟩ := hA (ε/2) (by positivity)
  obtain ⟨δC,hδC,hCε⟩ := hC (ε/4) (by positivity)
  refine ⟨min δW (min δA δC),lt_min hδW (lt_min hδA hδC),?_⟩
  intro s hs hsmall
  have hsW := hsmall.trans_le (min_le_left _ _)
  have hsR := hsmall.trans_le (min_le_right δW _)
  have hsA := hsR.trans_le (min_le_left _ _)
  have hsC := hsR.trans_le (min_le_right δA _)
  have hAE : |A s-s^2*Q₀|≤(ε/2)*s^2 := hAε s hs hsA
  have hCE : |C s/s-L|≤ε/4 := hCε s hs hsC
  have hChange : C s/s-L=(C s-s*L)/s := by
    rw [sub_div,mul_comm s L,mul_div_cancel_right₀ _ hs]
  rw [hChange,abs_div] at hCE
  have hCE' : |C s-s*L|≤(ε/4)* |s| := (div_le_iff₀ (abs_pos.mpr hs)).mp hCE
  rw [hW s hs hsW]
  have hAlgebra : A s-2*s*C s+s^2*J-s^2*(Q₀-2*L+J) =
      (A s-s^2*Q₀)-2*s*(C s-s*L) := by ring
  rw [hAlgebra]
  calc
    _ ≤ |A s-s^2*Q₀|+|2*s*(C s-s*L)| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        (abs_sub_le (A s-s^2*Q₀) 0 (2*s*(C s-s*L)))
    _ ≤ (ε/2)*s^2+(2* |s|)*((ε/4)* |s|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact add_le_add hAE (mul_le_mul_of_nonneg_left hCE' (by positivity))
    _ = ε*s^2 := by rw [← sq_abs s]; ring

end TuranConvex
