module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Repeated vertical angular integration by parts on a genuine half-line -/

public section

open Filter MeasureTheory
open scoped BigOperators ContDiff Topology

namespace TuranConvex

private theorem verticalAngular_derivative_tsupport_subset (A : ℝ → ℂ) (k : ℕ) :
    tsupport (iteratedDeriv k A) ⊆ tsupport A := by
  induction k with
  | zero => simp only [iteratedDeriv_zero, Set.Subset.rfl]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

/-- One vertical integration by parts on the actual closed half-line. An
actual lower point below the compact support removes the lower trace. -/
theorem verticalAngular_Iic_ibp_step
    (A : ℝ → ℂ) (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A)
    (l g L : ℝ) (hBelow : tsupport A ⊆ Set.Ioi l) (hL : 0 < L) :
    let c := (Complex.I * (L : ℂ))⁻¹
    let E := fun t : ℝ ↦ Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
    (∫ t in Set.Iic g, E t * A t) =
      -E g * c * A g + c * (∫ t in Set.Iic g, E t * deriv A t) := by
  let z := Complex.I * (L : ℂ)
  let c := z⁻¹
  let E (t : ℝ) := Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
  let V (t : ℝ) := -c * E t
  change (∫ t in Set.Iic g, E t * A t) =
    -E g * c * A g + c * (∫ t in Set.Iic g, E t * deriv A t)
  have hz : z ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hL.ne')
  have hcZ : c * z = 1 := inv_mul_cancel₀ hz
  have hEder (t : ℝ) : HasDerivAt E (E t * -z) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      simpa only [Complex.ofReal_one] using! (hasDerivAt_id' t).ofReal_comp
    have heq : (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ))) = E := by
      funext s
      unfold E z
      push_cast
      ring_nf
    have h := (hd.const_mul (-z)).cexp
    simpa only [mul_one, heq, congrFun heq t] using h
  have hVd (t : ℝ) : HasDerivAt V (E t) t := by
    have hv := (hEder t).const_mul (-c)
    have heq : -c * (E t * -z) = E t := by
      calc
        _ = E t * (c*z) := by ring
        _ = _ := by rw [hcZ, mul_one]
    simpa only [V, heq] using hv
  have hEc : Continuous E := continuous_iff_continuousAt.2
    fun t ↦ (hEder t).continuousAt
  have hVc : Continuous V := continuous_iff_continuousAt.2
    fun t ↦ (hVd t).continuousAt
  have hAc : Continuous A := hA.continuous
  have hAd : Differentiable ℝ A := (contDiff_one_iff_deriv.mp hA).1
  have hAdc : Continuous (deriv A) := (contDiff_one_iff_deriv.mp hA).2
  have hAI : Integrable (A * E) :=
    (hAc.mul hEc).integrable_of_hasCompactSupport hc.mul_right
  have hDI : Integrable (deriv A * V) :=
    (hAdc.mul hVc).integrable_of_hasCompactSupport hc.deriv.mul_right
  have hup : Tendsto (A * V) (𝓝[<] g) (𝓝 (A g * V g)) :=
    (hAc.mul hVc).continuousAt.continuousWithinAt
  have hlow : Tendsto (A * V) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot l] with t ht
    have hzero : A t = 0 := by
      by_contra hne
      exact (not_lt_of_ge ht.le)
        (hBelow (subset_tsupport A (Function.mem_support.mpr hne)))
    simp only [Pi.mul_apply, hzero, zero_mul]
  have hIBP := MeasureTheory.integral_Iic_mul_deriv_eq_deriv_mul
    (fun t _ ↦ (hAd t).hasDerivAt) (fun t _ ↦ hVd t) hAI.integrableOn hDI.integrableOn
    hup hlow
  have hpull :
      (∫ t in Set.Iic g, deriv A t * V t) =
        -c * (∫ t in Set.Iic g, E t * deriv A t) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t ↦ by
      dsimp only [V]
      ring
  calc
    _ = ∫ t in Set.Iic g, A t * E t :=
      integral_congr_ae (Eventually.of_forall fun t ↦ mul_comm _ _)
    _ = A g * V g - 0 - ∫ t in Set.Iic g, deriv A t * V t := hIBP
    _ = _ := by rw [hpull]; dsimp only [V]; ring

/-- The true half-line transform, with the signed terminal trace at every
order and the genuine remaining integral. No size restriction on g or
comparison between upper endpoints appears. -/
theorem verticalAngular_Iic_iterated_ibp
    (n : ℕ) (A : ℝ → ℂ) (hA : ContDiff ℝ n A) (hc : HasCompactSupport A)
    (g L : ℝ) (hL : 0 < L) :
    let c := (Complex.I * (L : ℂ))⁻¹
    let E := fun t : ℝ ↦ Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
    (∫ t in Set.Iic g, E t * A t) =
      -E g * (∑ j ∈ Finset.range n, c ^ (j+1) * iteratedDeriv j A g) +
        c ^ n * (∫ t in Set.Iic g, E t * iteratedDeriv n A t) := by
  let c := (Complex.I * (L : ℂ))⁻¹
  let E (t : ℝ) := Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
  change (∫ t in Set.Iic g, E t * A t) =
    -E g * (∑ j ∈ Finset.range n, c ^ (j+1) * iteratedDeriv j A g) +
      c ^ n * (∫ t in Set.Iic g, E t * iteratedDeriv n A t)
  obtain ⟨l,hl⟩ := hc.bddBelow
  have hs (k : ℕ) : tsupport (iteratedDeriv k A) ⊆ tsupport A :=
    verticalAngular_derivative_tsupport_subset A k
  have hcle (k : ℕ) (hk : k ≤ n) : Continuous (iteratedDeriv k A) :=
    hA.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hstep (k : ℕ) (hk : k < n) :
      (∫ t in Set.Iic g, E t * iteratedDeriv k A t) =
        -E g * c * iteratedDeriv k A g +
          c * (∫ t in Set.Iic g, E t * iteratedDeriv (k+1) A t) := by
    have hd : ContDiff ℝ 1 (iteratedDeriv k A) := by
      refine contDiff_one_iff_deriv.mpr ⟨hA.differentiable_iteratedDeriv k (by exact_mod_cast hk),?_⟩
      rw [← iteratedDeriv_succ]
      exact hcle (k+1) (Nat.succ_le_of_lt hk)
    have hck : HasCompactSupport (iteratedDeriv k A) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (hs k)
    have hBelow : tsupport (iteratedDeriv k A) ⊆ Set.Ioi (l-1) :=
      fun t ht ↦ (sub_lt_self l zero_lt_one).trans_le (hl (hs k ht))
    simpa only [iteratedDeriv_succ] using
      verticalAngular_Iic_ibp_step (iteratedDeriv k A) hd hck (l-1) g L hBelow hL
  have H (k : ℕ) (hk : k ≤ n) :
      (∫ t in Set.Iic g, E t * A t) =
        -E g * (∑ j ∈ Finset.range k, c ^ (j+1) * iteratedDeriv j A g) +
          c ^ k * (∫ t in Set.Iic g, E t * iteratedDeriv k A t) := by
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero,
        iteratedDeriv_zero, one_mul, zero_add]
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk), hstep k (Nat.lt_of_succ_le hk), Finset.sum_range_succ,
        pow_succ c k]
      ring
  exact H n le_rfl

/-- A single bound for the actual n-th bulk remainder, uniform in the
upper endpoint and in any family of vertical slices with a common support
interval and the same derivative bound. -/
theorem verticalAngular_Iic_remainder_le
    {P : Type*} (S : Set P) (n : ℕ) (A : P → ℝ → ℂ) (a b M : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hA : ∀ p ∈ S, ContDiff ℝ n (A p))
    (hSupport : ∀ p ∈ S, tsupport (A p) ⊆ Set.Icc a b)
    (hDerivative : ∀ p ∈ S, ∀ t ∈ Set.Icc a b, ‖iteratedDeriv n (A p) t‖ ≤ M) :
    ∀ p ∈ S, ∀ g L : ℝ, 0 < L →
      let c := (Complex.I * (L : ℂ))⁻¹
      let E := fun t : ℝ ↦ Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
      ‖c ^ n * (∫ t in Set.Iic g, E t * iteratedDeriv n (A p) t)‖ ≤
        ((b-a) * M) / L ^ n := by
  intro p hp g L hL
  let c := (Complex.I * (L : ℂ))⁻¹
  let E (t : ℝ) := Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
  let B := iteratedDeriv n (A p)
  change ‖c ^ n * (∫ t in Set.Iic g, E t * B t)‖ ≤ ((b-a) * M) / L ^ n
  have hBsupport : tsupport B ⊆ Set.Icc a b :=
    (verticalAngular_derivative_tsupport_subset (A p) n).trans (hSupport p hp)
  have hBcompact : HasCompactSupport B :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport B) hBsupport
  have hBcont : Continuous B := (hA p hp).continuous_iteratedDeriv' n
  have hBint : Integrable (fun t ↦ ‖B t‖) :=
    (hBcont.integrable_of_hasCompactSupport hBcompact).norm
  have hE1 (t : ℝ) : ‖E t‖ = 1 := by
    rw [show E t = Complex.exp (((-(L*t) : ℝ) : ℂ) * Complex.I) by
      unfold E
      push_cast
      ring_nf, Complex.norm_exp_ofReal_mul_I]
  have hbound : ‖∫ t in Set.Iic g, E t * B t‖ ≤ (b-a) * M := by
    calc
      _ ≤ ∫ t in Set.Iic g, ‖E t * B t‖ := norm_integral_le_integral_norm _
      _ = ∫ t in Set.Iic g, ‖B t‖ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t ↦ by
          change ‖E t * B t‖ = ‖B t‖
          rw [norm_mul, hE1, one_mul]
      _ ≤ ∫ t : ℝ, ‖B t‖ :=
        setIntegral_le_integral hBint (Eventually.of_forall fun t ↦ norm_nonneg (B t))
      _ = ∫ t in Set.Icc a b, ‖B t‖ := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        have hB0 : B t = 0 := by
          by_contra hne
          exact ht (hBsupport (subset_tsupport B (Function.mem_support.mpr hne)))
        simp only [hB0, norm_zero]
      _ ≤ ∫ _t in Set.Icc a b, ‖M‖ :=
        setIntegral_mono_on hBint.integrableOn
          (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc
          (fun t ht ↦ (hDerivative p hp t ht).trans_eq (Real.norm_of_nonneg hM).symm)
      _ = _ := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hab, Real.norm_of_nonneg hM, smul_eq_mul]
  have hcn : ‖c‖ = L⁻¹ := by
    dsimp only [c]
    rw [norm_inv, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hL.le, one_mul]
  rw [norm_mul, norm_pow, hcn, inv_pow, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (pow_nonneg hL.le n))).trans_eq (mul_comm _ _)

end TuranConvex
