module

public import TuranConvex.CreasedGlobalOffTip
public import TuranConvex.CreasedTipGraphs
public import TuranConvex.ActualLocalAsymptoticCriterion
import TuranConvex.RealCorrection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all TuranConvex.CreasedSections
import all TuranConvex.Interface

public import TuranConvex.CreasedTipCutoffs
import all TuranConvex.CreasedTipCutoffs
public import TuranConvex.CreasedTipReflection

/-! # Physical six-tip whole-window assembly from the actual upper-tip estimates -/

public section
open Filter MeasureTheory
open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- Conditional assembly on the three genuine physical upper tip estimates.
The off-tip contribution is not assumed: it is supplied by the independently
proved rapid decay theorem for the literal creased body and cutoff. -/
theorem creased_boundedWindowModel_of_upper_tip_asymptotics {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections (symmetricStripPolynomial ell k ε) b v h κ a K zLower zUpper)
    (χ : Fin 3 → Ambient d → ℝ) (χoff : Ambient d → ℝ) (c : Fin 3 → ℂ)
    (hχ : ∀ i, Continuous (χ i) ∧ HasCompactSupport (χ i))
    (hχoff : ContDiff ℝ ∞ χoff) (hχoffc : HasCompactSupport χoff)
    (hTip : ∀ i, creaseSectionPoint b v h a i (zLower i) ∉ tsupport χoff ∧
      creaseUpperTip b v h a zUpper i ∉ tsupport χoff)
    (hpart : ∀ x ∈ (K.1 : Set (Ambient d)),
      χoff x + (∑ i, (χ i x + χ i (-x))) = 1)
    (hUpper : ∀ i R, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ u : Ambient d, ‖u‖ ≤ R →
      let ξ := L • b v + u
      ‖angularFourier (fun x ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ i x : ℂ)) ξ -
        (c i * Complex.exp (-Complex.I *
          (inner ℝ (creaseUpperTip b v h a zUpper i) ξ : ℂ))) / (L : ℂ)^d‖
        ≤ C / L^(d+1)) :
    BoundedWindowModel (K.1 : Set (Ambient d)) (creaseUpperTip b v h a zUpper)
      (fun i ↦ 2 * ‖c i‖) (fun i ↦ -(c i).arg) (b v) (d : ℝ) := by
  classical
  intro R hR τ hτ
  let S := (K.1 : Set (Ambient d))
  let p := creaseUpperTip b v h a zUpper
  let A := determinantModel p (fun i ↦ 2 * ‖c i‖) (fun i ↦ -(c i).arg)
  let loc (f : Ambient d → ℝ) : Ambient d → ℂ :=
    fun x ↦ bodyIndicator S x * (f x : ℂ)
  have hχoffn : ContDiff ℝ (d+2 : ℕ) χoff := hχoff.of_le (by simp)
  obtain ⟨Coff,_hCoff,hoff⟩ := creased_offTip_fourier_decay
    (n := d+1) ell k hk ε hε b v h κ a K zLower zUpper hs
    χoff hχoffn hχoffc hTip R hR
  choose C _hC hEach using (fun i ↦ hUpper i R hR)
  let Ctot : ℝ := Coff + 2 * ∑ i, C i
  filter_upwards [eventually_ge_atTop (max 1 (Ctot / τ + 1)),
    Filter.eventually_all.mpr hEach] with L hlarge hUs
  intro u hu
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hlarge
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let ξ := L • b v + u
  let ph : Ambient d → ℂ := fun x ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))
  let negχ (i : Fin 3) : Ambient d → ℝ := fun x ↦ χ i (-x)
  have hS : MeasurableSet S := K.1.isCompact.isClosed.measurableSet
  have hph : Continuous ph := (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).cexp
  have hI (f : Ambient d → ℝ) (hc : Continuous f) (hsupp : HasCompactSupport f) :
      Integrable (fun x ↦ ph x * loc f x) := by
    let g : Ambient d → ℂ := fun x ↦ ph x * (f x : ℂ)
    have hgc : Continuous g := hph.mul (Complex.continuous_ofReal.comp hc)
    have hgs : HasCompactSupport g := (hsupp.comp_left Complex.ofReal_zero).mul_left
    refine ((hgc.integrable_of_hasCompactSupport hgs).indicator hS).congr ?_
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [g,loc,bodyIndicator,hx]
  have hIoff := hI χoff hχoff.continuous hχoffc
  have hIu (i : Fin 3) := hI (χ i) (hχ i).1 (hχ i).2
  have hId (i : Fin 3) := hI (negχ i) ((hχ i).1.comp continuous_neg)
    ((hχ i).2.comp_homeomorph (Homeomorph.neg (Ambient d)))
  have hIs (i : Fin 3) : Integrable (fun x ↦
      ph x * loc (χ i) x + ph x * loc (negχ i) x) := (hIu i).add (hId i)
  let F (f : Ambient d → ℝ) := angularFourier (loc f) ξ
  let T (i : Fin 3) := F (χ i)
  have hlin : angularFourier (bodyIndicator S) ξ =
      F χoff + ∑ i, (T i + star (T i)) := by
    calc
      _ = ∫ x, ph x * loc χoff x +
          ∑ i, (ph x * loc (χ i) x + ph x * loc (negχ i) x) := by
        unfold angularFourier
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ S
        · have hp := congrArg Complex.ofReal (hpart x hx)
          simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_one] at hp
          change ph x * bodyIndicator S x = _
          simp only [loc,bodyIndicator,Set.indicator_of_mem hx,one_mul,negχ]
          calc
            ph x * 1 = ph x * ((χoff x : ℂ) + ∑ i, ((χ i x : ℂ) + (χ i (-x) : ℂ))) := by rw [hp]
            _ = _ := by rw [mul_add,Finset.mul_sum]; simp only [mul_add]
        · change ph x * bodyIndicator S x = _
          simp [loc,bodyIndicator,hx]
      _ = _ := by
        have hIsum : Integrable (fun x ↦ ∑ i : Fin 3,
            (ph x * loc (χ i) x + ph x * loc (negχ i) x)) :=
          integrable_finsetSum Finset.univ (fun i _ ↦ hIs i)
        calc
          _ = F χoff + (∫ x, ∑ i : Fin 3, (ph x * loc (χ i) x + ph x * loc (negχ i) x)) :=
            integral_add hIoff hIsum
          _ = F χoff + ∑ i : Fin 3, (∫ x, ph x * loc (χ i) x + ph x * loc (negχ i) x) :=
            congrArg (fun z : ℂ ↦ F χoff + z)
              (integral_finsetSum Finset.univ (fun i _ ↦ hIs i))
          _ = _ := by
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            calc
              _ = F (χ i) + F (negχ i) := integral_add (hIu i) (hId i)
              _ = _ := congrArg (fun z : ℂ ↦ T i + z)
                (reflected_body_cutoff_angularFourier K (χ i) ξ)
  let W (i : Fin 3) := c i * Complex.exp (-Complex.I * (inner ℝ (p i) ξ : ℂ))
  let U (i : Fin 3) := W i / (L : ℂ)^d
  have hUbound (i : Fin 3) : ‖T i - U i‖ ≤ C i / L^(d+1) := hUs i u hu
  have hpair (i : Fin 3) : ‖(T i + star (T i)) - (U i + star (U i))‖ ≤ 2 * (C i / L^(d+1)) := by
    have he : (T i + star (T i)) - (U i + star (U i)) = (T i - U i) + star (T i - U i) := by
      rw [star_sub]
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    simp only [Complex.star_def,Complex.norm_conj]
    linarith only [hUbound i]
  have hLead : (∑ i, (U i + star (U i))) = ((A ξ : ℝ) : ℂ) / (L : ℂ)^d := by
    rw [show (A ξ : ℂ) = ∑ i, (W i + star (W i)) from
      (paired_tip_fourier_model p c ξ).symm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [U,star_div₀,star_pow,Complex.star_def,Complex.conj_ofReal,add_div]
  have hErr : angularFourier (bodyIndicator S) ξ - (A ξ : ℂ) / (L : ℂ)^d =
      F χoff + ∑ i, ((T i + star (T i)) - (U i + star (U i))) := by
    rw [hlin,← hLead,Finset.sum_sub_distrib]
    ring
  have ho : ‖F χoff‖ ≤ Coff / L^(d+1) := hoff L hL1 u hu
  have hSmall : ‖angularFourier (bodyIndicator S) ξ - (A ξ : ℂ) / (L : ℂ)^d‖ ≤
      Ctot / L^(d+1) := by
    rw [hErr]
    calc
      _ ≤ ‖F χoff‖ + ∑ i, ‖(T i + star (T i)) - (U i + star (U i))‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ Coff / L^(d+1) + ∑ i, 2 * (C i / L^(d+1)) :=
        add_le_add ho (Finset.sum_le_sum fun i _ ↦ hpair i)
      _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_div]; simp only [Ctot]; ring
  have hLn : (L : ℂ)^d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  have hScale : (L : ℂ)^d *
      (angularFourier (bodyIndicator S) ξ - (A ξ : ℂ) / (L : ℂ)^d) =
      (L : ℂ)^d * angularFourier (bodyIndicator S) ξ - (A ξ : ℂ) := by
    rw [mul_sub, mul_div_cancel₀ (A ξ : ℂ) hLn]
  change ‖((L^(d : ℝ) : ℝ) : ℂ) * angularFourier (bodyIndicator S) ξ - (A ξ : ℂ)‖ < τ
  rw [Real.rpow_natCast,Complex.ofReal_pow,← hScale,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hL]
  calc
    _ ≤ L^d * (Ctot / L^(d+1)) := mul_le_mul_of_nonneg_left hSmall (pow_nonneg hL.le _)
    _ = Ctot/L := by
      rw [pow_succ]
      field_simp [hL.ne',pow_ne_zero d hL.ne']
    _ < τ := by
      apply (div_lt_iff₀ hL).mpr
      have he : Ctot / τ < L := (lt_add_of_pos_right _ zero_lt_one).trans_le
        ((le_max_right 1 (Ctot/τ+1)).trans hlarge)
      simpa only [mul_comm L τ] using (div_lt_iff₀ hτ).mp he

end TuranConvex
