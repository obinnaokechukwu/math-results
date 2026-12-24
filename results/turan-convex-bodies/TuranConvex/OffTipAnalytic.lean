module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.Ring
/-! # Moving-interval calculus and uniform angular decay -/

public section
open MeasureTheory
open scoped Topology FourierTransform
namespace TuranConvex

/-- Moving endpoints reduce by a true affine substitution to one parametric
integral over the fixed Lebesgue interval [0,1]. Both orientations are needed. -/
theorem offTip_movingInterval_contDiffOn {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (n : ℕ) (U : Set H) (hU : IsOpen U) (β : H → ℝ)
    (hβ : ContDiffOn ℝ n β U) (A : H × ℝ → ℂ)
    (hA : ContDiffOn ℝ n A (U ×ˢ Set.univ)) (l r : ℝ) :
    ContDiffOn ℝ n (fun p ↦ ∫ t in l..β p, A (p,t)) U ∧
    ContDiffOn ℝ n (fun p ↦ ∫ t in β p..r, A (p,t)) U := by
  have moving (a b : H → ℝ) (ha : ContDiffOn ℝ n a U) (hb : ContDiffOn ℝ n b U) :
      ContDiffOn ℝ n (fun p ↦ ∫ t in a p..b p, A (p,t)) U := by
    let G : H → ℝ → ℂ := fun p t ↦ A (p, a p + (b p-a p)*t)
    let V := U ×ˢ Set.uIcc (0:ℝ) 1
    have ha' : ContDiffOn ℝ n (fun x : H × ℝ ↦ a x.1) V :=
      ha.comp contDiff_fst.contDiffOn (fun _ hx ↦ hx.1)
    have hb' : ContDiffOn ℝ n (fun x : H × ℝ ↦ b x.1) V :=
      hb.comp contDiff_fst.contDiffOn (fun _ hx ↦ hx.1)
    have ht : ContDiffOn ℝ n (fun x : H × ℝ ↦ x.2) V :=
      contDiff_snd.contDiffOn
    have hm : ContDiffOn ℝ n
        (fun x : H × ℝ ↦ (x.1, a x.1 + (b x.1-a x.1)*x.2)) V :=
      contDiff_fst.contDiffOn.prodMk (ha'.add ((hb'.sub ha').mul ht))
    have hG : ContDiffOn ℝ n G.uncurry V :=
      hA.comp hm (fun _ hx ↦ ⟨hx.1, Set.mem_univ _⟩)
    have hi : ContDiffOn ℝ n (fun p ↦ ∫ t in (0:ℝ)..1, G p t) U :=
      hG.parametric_intervalIntegral hU
    refine ((hb.sub ha).smul hi).congr ?_
    intro p _
    change (∫ t in a p..b p, A (p,t)) =
      (b p-a p) • (∫ t in (0:ℝ)..1, A (p,a p+(b p-a p)*t))
    have hba : a p + (b p-a p) = b p := by ring
    simpa only [mul_zero, add_zero, mul_one, hba] using
      (intervalIntegral.smul_integral_comp_add_mul (f := fun t ↦ A (p,t))
        (a := 0) (b := 1) (b p-a p) (a p)).symm
  exact ⟨moving _ β contDiffOn_const hβ, moving β _ hβ contDiffOn_const⟩

/-- Exactly n integrations by parts for the physical one-variable phase.
Compact support is actual topological support, not an endpoint hypothesis. -/
theorem offTip_interval_fourier_bound (n : ℕ) (A : ℝ → ℂ)
    (hA : ContDiff ℝ n A) (hc : HasCompactSupport A)
    (L : ℝ) (hL : 0 < L) :
    ‖∫ z : ℝ, Complex.exp (-Complex.I * ((L*z : ℝ) : ℂ)) * A z‖ ≤
      (∫ z : ℝ, ‖iteratedDeriv n A z‖) / L^n := by
  have hs (k : ℕ) : HasCompactSupport (iteratedDeriv k A) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hc
    | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have hi (k : ℕ) (hk : (k : ℕ∞) ≤ (n : ℕ∞)) : Integrable (iteratedDeriv k A) :=
    (hA.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport (hs k)
  let w := L / (2 * Real.pi)
  have hp : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hscale : 2 * Real.pi * w = L := by
    dsimp only [w]
    rw [← mul_div_assoc, mul_div_cancel_left₀ L hp]
  have hδ : (2 : ℂ) * (Real.pi : ℂ) * (w : ℂ) = (L : ℂ) := by
    exact_mod_cast hscale
  have hphase (z : ℝ) :
      ((-2 * Real.pi * z * w : ℝ) : ℂ) * Complex.I =
        -Complex.I * ((L*z : ℝ) : ℂ) := by
    calc
      _ = (((-(2 * Real.pi * w * z)) : ℝ) : ℂ) * Complex.I := by
        congr 1
        ring
      _ = _ := by rw [hscale]; push_cast; ring
  have hangular : 𝓕 A w =
      ∫ z : ℝ, Complex.exp (-Complex.I * ((L*z : ℝ) : ℂ)) * A z := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun z ↦ by simp only [smul_eq_mul, hphase z])
  have hF := congrFun (Real.fourier_iteratedDeriv
    (N := (n:ℕ∞)) (n := n) hA hi le_rfl) w
  change 𝓕 (iteratedDeriv n A) w =
    ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w : ℂ))^n * 𝓕 A w at hF
  have hmul : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w : ℂ) =
      (L : ℂ) * Complex.I := by
    calc
      _ = ((2 : ℂ) * (Real.pi : ℂ) * (w : ℂ)) * Complex.I := by ring
      _ = _ := by rw [hδ]
  rw [hmul, hangular] at hF
  have hN := congrArg norm hF
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hL, Complex.norm_I, mul_one] at hN
  apply (le_div_iff₀ (pow_pos hL n)).2
  rw [mul_comm, ← hN]
  exact Real.norm_fourier_le_integral_norm _ _

end TuranConvex
