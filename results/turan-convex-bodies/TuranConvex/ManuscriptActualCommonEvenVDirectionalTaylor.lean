module
public import TuranConvex.ManuscriptActualTaylorEvenMomentTargetBound
public import TuranConvex.ManuscriptAmbientLocalRayRule
public import TuranConvex.ManuscriptAmbientLiteralFourierSeries
import TuranConvex.ManuscriptActualTaylorEvenHomogeneousMoment
import TuranConvex.ManuscriptActualRealCompactFourierDirectionalJetRealMoment
import TuranConvex.ManuscriptRealLineEvenJetAndFourierPhase
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Metric
open scoped ContDiff

namespace TuranConvex

public theorem manuscript_actual_common_even_V_matches_scaled_directional_Taylor
    (d N : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (Z : E → ℂ) (p : FormalMultilinearSeries ℝ E ℂ)
      (_hp : HasFPowerSeriesAt Z p 0) (_hZ0 : Z 0 = 0)
      (_hZreal : ∀ x, (Z x).im = 0) (_hZeven : Function.Even Z)
      (A : ℝ) (_hA : 0 ≤ A)
      (_hJ : ∀ (n : ℕ) (hn : n ≤ N) (α : ManuscriptTaylorBox (d+1) N),
        ‖manuscriptTaylorHomCoeff (p n) hn α‖ ≤ A),
      ∃ V : E → ℝ, ContDiff ℝ ∞ V ∧ Function.Even V ∧ HasCompactSupport V ∧
        tsupport V ⊆ ball 0 (1/2) ∧ Integrable V ∧
        MemLp (fun x => (V x : ℂ)) 2 volume ∧ (∫ x, V x) = 0 ∧
        Real.sqrt (∫ x, (V x)^2) ≤ C * A ∧
        ∀ (e : E) (_he : ‖e‖ = 1) (h : ℝ) (n : ℕ) (_hn : n ≤ N),
          iteratedDeriv n (fun t : ℝ =>
            compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
              ((t / h) • e)) 0 =
          iteratedDeriv n (fun t : ℝ => Z ((t / h) • e)) 0 := by
  intro E
  obtain ⟨C,hC,selectV⟩ := manuscript_actual_common_even_zero_mass_moment_family (d+1) N
  refine ⟨C * (N.factorial : ℝ),mul_nonneg hC (Nat.cast_nonneg _),?_⟩
  intro Z p hp hZ0 hZreal hZeven A hA hJ
  let T := manuscriptActualTaylorEvenMomentTarget (N := N) p
  obtain ⟨hT0,hTnorm⟩ := manuscript_actual_Taylor_even_moment_target_zero_and_bound
    (N := N) Z p hp hZ0 A hA hJ
  obtain ⟨V,hVA,hVE,hVC,hVS,hVI,hV2,hV0,hVM,hVB⟩ := selectV T hT0
  refine ⟨V,hVA,hVE,hVC,hVS,hVI,hV2,hV0,?_,?_⟩
  · exact hVB.trans ((mul_le_mul_of_nonneg_left hTnorm hC).trans_eq (mul_assoc _ _ _).symm)
  let D : E → ℂ := fun x => (V x : ℂ)
  let F := compareShapeVariation_manuscriptLiteralFourier D
  have hDSupp (x : E) (hx : D x ≠ 0) : ‖x‖ ≤ 1 := by
    have hVx : V x ≠ 0 := fun h => hx (by simp [D,h])
    have H := hVS (subset_tsupport V (Function.mem_support.mpr hVx))
    rw [mem_ball,dist_zero_right] at H
    exact H.le.trans (by norm_num)
  have hUnit : tsupport V ⊆ closedBall 0 1 := by
    intro x hx
    have H := hVS hx
    rw [mem_ball,dist_zero_right] at H
    rw [mem_closedBall,dist_zero_right]
    exact H.le.trans (by norm_num)
  let pV := manuscriptAmbientFourierMoments D
  have hpV : HasFPowerSeriesAt F pV 0 :=
    (manuscript_ambient_literal_fourier_has_series D hVI.ofReal 1 hDSupp).hasFPowerSeriesAt
  have hDiagReal (e : E) (n : ℕ) :
      ((((p n) (fun _ => e)).re : ℝ) : ℂ) = (p n) (fun _ => e) := by
    let qR := Complex.reCLM.compFormalMultilinearSeries p
    let q := Complex.ofRealCLM.compFormalMultilinearSeries qR
    have hEq : (fun x : E => Complex.ofRealCLM (Complex.reCLM (Z x))) = Z := by
      funext x
      change (((Z x).re : ℝ) : ℂ) = Z x
      exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hZreal x))
    obtain ⟨r,hr⟩ := hp
    have hrq : HasFPowerSeriesOnBall
        (fun x : E => Complex.ofRealCLM (Complex.reCLM (Z x))) q 0 r :=
      Complex.ofRealCLM.comp_hasFPowerSeriesOnBall (Complex.reCLM.comp_hasFPowerSeriesOnBall hr)
    rw [hEq] at hrq
    have H := (manuscript_ambient_series_unscaled_ray_at_zero ⟨r,hrq⟩ e n).symm.trans
      (manuscript_ambient_series_unscaled_ray_at_zero ⟨r,hr⟩ e n)
    have hFact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    apply smul_right_injective ℂ hFact
    simpa only [q,qR,ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,
      Complex.reCLM_apply,Complex.ofRealCLM_apply] using H
  have hOddMoment (e : E) (n : ℕ) (hn : Odd n) : (∫ x, V x * (inner ℝ e x)^n) = 0 := by
    let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let f : E → ℝ := fun x => V x * (inner ℝ e x)^n
    have H := L.measurePreserving.integral_comp' (f := L.toMeasurableEquiv) f
    change (∫ x, f (L x)) = ∫ x, f x at H
    have hOdd : (fun x => f (L x)) = fun x => -f x := by
      funext x
      change V (-x) * (inner ℝ e (-x))^n = -(V x * (inner ℝ e x)^n)
      rw [hVE x,inner_neg_right,hn.neg_pow,mul_neg]
    rw [hOdd,integral_neg] at H
    exact CharZero.eq_neg_self_iff.mp H.symm
  intro e he h n hn
  have hJet :
      iteratedDeriv n (fun t : ℝ => F (t • e)) 0 =
        iteratedDeriv n (fun t : ℝ => Z (t • e)) 0 := by
    have hPhase := manuscript_actual_real_compact_Fourier_directional_jet_real_moment e he V
      hVA.continuous hVC hUnit n
    change iteratedDeriv n (fun t : ℝ => F (t • e)) 0 = _ at hPhase
    rcases Nat.even_or_odd n with hE | hO
    · obtain ⟨j,hj⟩ := hE
      have h2 : n = 2*j := hj.trans (two_mul _).symm
      have hP : n % 2 = 0 := by omega
      have hJhalf : n / 2 = j := by omega
      rw [hPhase,manuscript_actual_Taylor_target_integral_eq_homogeneous_diagonal
        p hn hP e V hVA.continuous hVC hVM,
        manuscript_ambient_series_unscaled_ray_at_zero hp e n]
      have hSign : (-Complex.I)^n = (((-1 : ℝ)^(n / 2) : ℝ) : ℂ) := by
        rw [hJhalf,h2,manuscript_negative_Fourier_phase_even_power]
      rw [hSign,Complex.real_smul,← hDiagReal e n]
      let a : ℝ := (-1)^(n/2)
      have haa : a*a = 1 := by
        change (-1 : ℝ)^(n/2) * (-1)^(n/2) = 1
        rw [← mul_pow]
        simp
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      change a * ((a * (n.factorial : ℝ)) * ((p n) (fun _ => e)).re) =
        (n.factorial : ℝ) * ((p n) (fun _ => e)).re
      calc
        _ = (a*a) * (n.factorial : ℝ) * ((p n) (fun _ => e)).re := by ac_rfl
        _ = _ := by rw [haa,one_mul]
    · have hEline : Function.Even (fun t : ℝ => Z (t • e)) := by
        intro t
        change Z ((-t) • e) = Z (t • e)
        rw [neg_smul,hZeven (t • e)]
      rw [hPhase,hOddMoment e n hO,
        manuscript_real_line_even_odd_jet_zero _ hEline n hO,Complex.ofReal_zero,mul_zero]
  have hFact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hDiag : (pV n) (fun _ => e) = (p n) (fun _ => e) := by
    rw [manuscript_ambient_series_unscaled_ray_at_zero hpV e n,
      manuscript_ambient_series_unscaled_ray_at_zero hp e n] at hJet
    exact (smul_right_injective ℂ hFact) hJet
  change iteratedDeriv n (fun t : ℝ => F ((t / h) • e)) 0 = _
  rw [manuscript_ambient_series_local_ray_at_zero hpV e h n,
    manuscript_ambient_series_local_ray_at_zero hp e h n,hDiag]

end TuranConvex
