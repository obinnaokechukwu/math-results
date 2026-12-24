module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology BigOperators ContDiff Nat Interval

namespace TuranConvex

/-- A genuine ordinary derivative chain on a signed open interval
gives the local smoothness needed by the stock integral Taylor
remainder, without supplying separate within-derivative data. -/
public theorem manuscript_tay_signed_jet_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (δ : ℝ)
    (hD : ∀ (j : ℕ) (x : ℝ), |x|<δ →
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x)
    (n : ℕ) : ContDiffOn ℝ n f (Ioo (-δ) δ) := by
  have hopen : IsOpen (Ioo (-δ) δ) := isOpen_Ioo
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hopen.uniqueDiffOn).2
  constructor
  · intro j _
    have h : ContinuousOn (iteratedDeriv j f) (Ioo (-δ) δ) :=
      fun x hx => (hD j x (abs_lt.mpr hx)).continuousAt.continuousWithinAt
    exact h.congr (fun x hx => iteratedDerivWithin_of_isOpen hopen hx)
  · intro j _
    have h : DifferentiableOn ℝ (iteratedDeriv j f) (Ioo (-δ) δ) :=
      fun x hx => (hD j x (abs_lt.mpr hx)).differentiableAt.differentiableWithinAt
    exact h.congr (fun x hx => iteratedDerivWithin_of_isOpen hopen hx)

/-- Claim 2's signed local Taylor estimate, through the literal
ordinary jets at zero. The norm bound comes from the actual
integral remainder. The top derivative majorant is the only
quantitative input and may depend on the fixed frequency. -/
public theorem manuscript_tay_signed_jet_remainder_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (δ C : ℝ) (k : ℕ)
    (hδ : 0<δ) (hC : 0≤C)
    (hD : ∀ (j : ℕ) (x : ℝ), |x|<δ →
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x)
    (hBound : ∀ x : ℝ, |x|<δ → ‖iteratedDeriv (k+1) f x‖≤C)
    (s : ℝ) (hs : |s|<δ) :
    ‖f s - ∑ j ∈ Finset.range (k+1),
        ((j ! : ℝ)⁻¹ * s^j) • iteratedDeriv j f 0‖ ≤
      C*|s|^(k+1)/(k ! : ℝ) := by
  classical
  by_cases hz : s=0
  · subst s
    have hsum : (∑ j ∈ Finset.range (k+1),
        ((j ! : ℝ)⁻¹ * (0:ℝ)^j) • iteratedDeriv j f 0) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [zero_pow hj]
      · intro h
        exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ k))).elim
    rw [hsum,sub_self,norm_zero]
    exact div_nonneg (mul_nonneg hC (pow_nonneg (abs_nonneg (0:ℝ)) _))
      (Nat.cast_nonneg _)
  let J := uIcc (0:ℝ) s
  let U := Ioo (-δ) δ
  have hU : IsOpen U := isOpen_Ioo
  have hsub : J ⊆ U := by
    intro x hx
    have hxs := abs_lt.mp hs
    change -δ<x ∧ x<δ
    by_cases h : 0≤s
    · have hx' : x∈Icc (0:ℝ) s := by
        simpa only [J,uIcc_of_le h] using hx
      exact ⟨by linarith only [hx'.1,hδ],hx'.2.trans_lt hxs.2⟩
    · have hx' : x∈Icc s (0:ℝ) := by
        simpa only [J,uIcc_of_ge (le_of_not_ge h)] using hx
      exact ⟨hxs.1.trans_le hx'.1,by linarith only [hx'.2,hδ]⟩
  have hLocal : ContDiffOn ℝ (k+1 : ℕ) f U :=
    manuscript_tay_signed_jet_contDiffOn f δ hD (k+1)
  have hJ : ContDiffOn ℝ (k+1 : ℕ) f J := hLocal.mono hsub
  have hUnique : UniqueDiffOn ℝ J := uniqueDiffOn_uIcc (Ne.symm hz)
  have hWithin (j : ℕ) (hj : j≤k+1) (x : ℝ) (hx : x∈J) :
      iteratedDerivWithin j f J x=iteratedDeriv j f x := by
    have hAt : ContDiffAt ℝ (k+1 : ℕ) f x :=
      hLocal.contDiffAt (hU.mem_nhds (hsub hx))
    exact iteratedDerivWithin_eq_iteratedDeriv hUnique
      (hAt.of_le (by exact_mod_cast hj)) hx
  have hTaylor : taylorWithinEval f k J 0 s =
      ∑ j ∈ Finset.range (k+1), ((j ! : ℝ)⁻¹*s^j) • iteratedDeriv j f 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [sub_zero,hWithin j (Finset.mem_range.mp hj).le 0 left_mem_uIcc]
  have hRemainder : f s - taylorWithinEval f k J 0 s =
      ∫ x in (0:ℝ)..s, ((s-x)^k/(k ! : ℝ)) • iteratedDerivWithin (k+1) f J x :=
    taylor_integral_remainder hJ
  have hFact : 0 < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hIntegrand (x : ℝ) (hx : x∈uIoc (0:ℝ) s) :
      ‖((s-x)^k/(k ! : ℝ)) • iteratedDerivWithin (k+1) f J x‖ ≤
        (|s|^k/(k ! : ℝ))*C := by
    have hxJ : x∈J := uIoc_subset_uIcc hx
    have hdist : |s-x|≤|s| := by
      by_cases h : 0≤s
      · have hx' : x∈Icc (0:ℝ) s := by
          simpa only [J,uIcc_of_le h] using hxJ
        rw [abs_of_nonneg h,abs_of_nonneg (sub_nonneg.mpr hx'.2)]
        linarith only [hx'.1]
      · have hn : s≤0 := le_of_not_ge h
        have hx' : x∈Icc s (0:ℝ) := by
          simpa only [J,uIcc_of_ge hn] using hxJ
        rw [abs_of_nonpos hn,abs_of_nonpos (sub_nonpos.mpr hx'.1)]
        linarith only [hx'.2]
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_pow,
      abs_of_nonneg hFact.le,hWithin (k+1) le_rfl x hxJ]
    exact mul_le_mul
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hdist _) hFact.le)
      (hBound x (abs_lt.mpr (hsub hxJ))) (norm_nonneg _)
      (div_nonneg (pow_nonneg (abs_nonneg _) _) hFact.le)
  have hN := intervalIntegral.norm_integral_le_of_norm_le_const hIntegrand
  rw [← hTaylor,hRemainder]
  calc
    _ ≤ (|s|^k/(k ! : ℝ))*C*|s-(0:ℝ)| := hN
    _ = C*|s|^(k+1)/(k ! : ℝ) := by rw [sub_zero,pow_succ]; ring

end TuranConvex
