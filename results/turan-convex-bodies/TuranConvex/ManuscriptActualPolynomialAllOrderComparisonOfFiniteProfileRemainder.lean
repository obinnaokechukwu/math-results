module

public import TuranConvex.ManuscriptActualOriginalFiniteMomentComparisonComplexValue
public import TuranConvex.ManuscriptActualPolynomialSupportFamily
import TuranConvex.ManuscriptContinuousFiniteCoefficientsUniformSum
import TuranConvex.ManuscriptActualOneRadialPolynomialProfileUpper
import TuranConvex.ManuscriptLiteralRadialProfileUnitAddScaled
import TuranConvex.ManuscriptAffineProfileNormUpper
import TuranConvex.ManuscriptActualUniformProfileRemainderWeightedEta
import TuranConvex.ManuscriptActualOriginalTuranValueAndGainComparable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal BigOperators Pointwise
namespace TuranConvex

/-- Local final composition of the actual polynomial-path argument in the
proof following Lemma tay. The genuine Claims 2 and 3 must supply the
common finite degree, continuous coefficient rows, and the uniform
literal H-norm remainder, on the same actual polynomial support body.
This theorem does not prove those premises. It derives the smallness,
weighted comparison, gain and uniform competitive discrepancy from them. -/
public theorem manuscript_actual_polynomial_all_order_comparison_of_finite_profile_remainder
    (d m k r : ℕ) (_hd : 0<d) (_hk : 0<k)
    (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j, ∀ z : Fin (d+1) → ℝ,
      MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j))
    (q : Fin k → sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j l, Continuous (fun θ => q j θ l))
    (δT Berr : ℝ) (hδT : 0<δT) (hBerr : 0≤Berr) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let S := sphere (0:E) 1
    let B := closedBall (0:E) 1
    let b := μ.real B
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let Θ := fun s : ℝ => compareShapeVariation_manuscriptLiteralFourier
      ((K s).indicator (fun _ : E => Complex.ofReal ((μ.real (K s))⁻¹)))
    let ψ := fun (s : ℝ) (θ : S) (t : ℝ) => Θ s ((t/h s θ.val) • θ.val)
    let qbar := fun (s : ℝ) (θ : S) (l : Fin (r+1)) =>
      ∑ j : Fin k, s^j.val*q j θ l
    let qs := fun (s : ℝ) (θ : S) (l : Fin (r+1)) =>
      (if l=0 then 1 else 0)+s*qbar s θ l
    let A := fun (s : ℝ) (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (qs s θ)) (t • (e:E))
    (∀ s : ℝ, |s|<δT → ∀ θ : S,
      Real.sqrt ((b*κ)*∫ ξ : E, ‖A s θ ‖ξ‖-ψ s θ ‖ξ‖‖^2 ∂μ) ≤
        Berr*|s|^(k+1)) →
    ∃ δ Cgain Cdist : ℝ, 0<δ ∧ 0≤Cgain ∧ 0≤Cdist ∧
      ∀ s : ℝ, |s|<δ →
        let T := manuscriptComplexTuranValue (K s)
        0≤T/(μ.real (K s))-1 ∧
          T/(μ.real (K s))-1≤Cgain*|s|^(2*(k+1)) ∧
          ∀ f : E → ℝ, ManuscriptRealTuranAdmissible (K s) f → μ.real (K s)≤∫ x, f x →
            let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
            let CK := fun x : E => ((μ.real (K s) : ℂ)⁻¹) *
              compareShapeVariation_literalAutocorrelation ((K s).indicator (fun _ : E => (1 : ℂ))) x
            ((κ)*∫ ξ : E, ‖F ξ-compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ)≤
              Cdist*|s|^(k+1) := by
  classical
  intro E μ S B b κ e h K Θ ψ qbar qs A hApprox
  obtain ⟨δB,hδB,hBody⟩ := manuscript_actual_polynomial_support_family (d+1) m P he
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  let I := Icc (-1:ℝ) 1
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let Q : I × S → Fin (r+1) → ℝ := fun p l => qbar p.1.val p.2 l
  have hQC (l : Fin (r+1)) : Continuous (fun p => Q p l) := by
    change Continuous (fun p : I × S => ∑ j : Fin k, p.1.val^j.val*q j p.2 l)
    exact continuous_finsetSum _ (fun j _ =>
      ((continuous_subtypeVal.comp continuous_fst).pow j.val).mul ((hq j l).comp continuous_snd))
  obtain ⟨C,hC,hCsum⟩ := manuscript_continuous_finite_coefficients_uniform_sum Q hQC
  have hb : 0<b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
    ((isCompact_closedBall (0:E) 1).measure_lt_top (μ := μ)).ne
  have heNorm : ‖(e:E)‖=1 := mem_sphere_zero_iff_norm.mp e.property
  let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
    compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ : E => (1 : ℂ))) (t • (e:E))
  let R := fun (s : ℝ) (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
    compareShapeVariation_manuscriptLiteralFourier
      (manuscriptBallPolynomialDensity (d+1) r (qbar s θ)) (t • (e:E))
  have hNorm (s : ℝ) (hs : |s|≤1) (θ : S) :
      Real.sqrt ((b*κ)*∫ ξ : E, ‖A s θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ)≤C*|s| := by
    have hI : s∈I := abs_le.mp hs
    have hSum : ∑ l : Fin (r+1), |qbar s θ l|≤C := hCsum (⟨s,hI⟩,θ)
    have hR : Real.sqrt ((b*κ)*∫ ξ : E, ‖R s θ ‖ξ‖‖^2 ∂μ)≤C :=
      manuscript_actual_one_radial_polynomial_profile_upper
        (d+1) r (qbar s θ) (e:E) heNorm C hC hSum hb
    have hAff (ξ : E) : A s θ ‖ξ‖=Φ ‖ξ‖+(s:ℂ)*R s θ ‖ξ‖ :=
      manuscript_literal_radial_profile_unit_add_scaled (d+1) r (qbar s θ) s (e:E) ‖ξ‖
    exact manuscript_affine_profile_norm_upper μ
      (fun ξ : E => A s θ ‖ξ‖) (fun ξ : E => Φ ‖ξ‖) (fun ξ : E => R s θ ‖ξ‖)
      s (b*κ) C hAff hR
  have hqM (s : ℝ) (l : Fin (r+1)) : Measurable (fun θ => qs s θ l) := by
    apply Continuous.measurable
    change Continuous (fun θ : S => (if l=0 then 1 else 0)+s*(∑ j : Fin k, s^j.val*q j θ l))
    exact continuous_const.add (continuous_const.mul
      (continuous_finsetSum _ (fun j _ => continuous_const.mul (hq j l))))
  obtain ⟨Cτ,Cε,Cstar,hCτ,hCε,hCstar,hCmp⟩ :=
    manuscript_actual_original_finite_moment_comparison_complex_value d r
  let M := (2:ℝ)^(d+1)
  let D := Real.sqrt M*Berr
  let Fbound := (4+Cstar)*D^2
  let V := M^2*(4*Real.sqrt M+5)
  have hD : 0≤D := mul_nonneg (Real.sqrt_nonneg _) hBerr
  have hFbound : 0≤Fbound := mul_nonneg (add_nonneg (by norm_num) hCstar) (sq_nonneg _)
  have hV : 0≤V := mul_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by norm_num))
  let δτ := (1/8:ℝ)/(Cτ*C+1)
  let δε := (1/8:ℝ)/(Cε*D+1)
  have hτpos : 0<Cτ*C+1 := by positivity
  have hεpos : 0<Cε*D+1 := by positivity
  have hδτ : 0<δτ := div_pos (by norm_num) hτpos
  have hδε : 0<δε := div_pos (by norm_num) hεpos
  let δ := min δT (min δB (min 1 (min δτ δε)))
  have hδ : 0<δ :=
    lt_min hδT (lt_min hδB (lt_min zero_lt_one (lt_min hδτ hδε)))
  refine ⟨δ,M^2*Fbound,V*(Real.sqrt Fbound+Fbound),hδ,
    mul_nonneg (sq_nonneg _) hFbound,
    mul_nonneg hV (add_nonneg (Real.sqrt_nonneg _) hFbound),?_⟩
  intro s hs T
  have hsT := hs.trans_le (min_le_left _ _)
  have hs₁ := hs.trans_le (min_le_right δT _)
  have hsB := hs₁.trans_le (min_le_left _ _)
  have hs₂ := hs₁.trans_le (min_le_right δB _)
  have hsSmall : |s|≤1 := (hs₂.trans_le (min_le_left _ _)).le
  have hs₃ := hs₂.trans_le (min_le_right (1:ℝ) _)
  have hsτ := hs₃.trans_le (min_le_left _ _)
  have hsε := hs₃.trans_le (min_le_right _ _)
  obtain ⟨hK,hConv,hEven,_,hHalf,hTop,hOwn,_,_⟩ := hBody s hsB
  let H := fun θ : S => sSup ((fun x => inner ℝ (θ:E) x) '' K s)
  have hH (θ : S) : H θ=h s θ.val := by
    change sSup ((fun x => inner ℝ (θ:E) x) '' K s)=_
    rw [show (fun x : E => inner ℝ (θ:E) x) = (fun x : E => inner ℝ x θ.val) from
      funext (fun x => real_inner_comm x θ.val)]
    exact (hOwn θ).2.2
  let ω := ((μ.toSphere univ)⁻¹ • μ.toSphere).withDensity
    (fun θ => (Real.toNNReal (((H θ)^(d+1))⁻¹) : ℝ≥0∞))
  let Erow := fun θ : S => (b*κ)*∫ ξ : E,
    ‖A s θ ‖ξ‖-Θ s ((‖ξ‖/H θ) • (θ:E))‖^2 ∂μ
  let a := |s|^(k+1)
  have ha : 0≤a := pow_nonneg (abs_nonneg s) _
  have hPow : |s|^k≤1 := pow_le_one₀ (abs_nonneg s) hsSmall
  have haS : a≤|s| := by
    change |s|^(k+1)≤|s|
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hPow (abs_nonneg s)).trans_eq (one_mul _)
  have haOne : a≤1 := haS.trans hsSmall
  let τ := C*|s|
  let η := Real.sqrt (∫ θ : S,Erow θ ∂ω)
  have hτ : 0≤τ := mul_nonneg hC (abs_nonneg s)
  have hRow (θ : S) : Real.sqrt (Erow θ)≤Berr*a := by
    change Real.sqrt ((b*κ)*∫ ξ : E,
      ‖A s θ ‖ξ‖-Θ s ((‖ξ‖/H θ) • θ.val)‖^2 ∂μ)≤Berr*a
    rw [hH θ]
    exact hApprox s hsT θ
  have hEta : η≤D*a := by
    have hh := (manuscript_actual_uniform_profile_remainder_weighted_eta
      r (K s) hK hHalf hTop (qs s) (hqM s) τ (Berr*a) hτ
        (mul_nonneg hBerr ha) (hNorm s hsSmall) hRow).2
    change η≤Real.sqrt M*(Berr*a) at hh
    calc
      η≤Real.sqrt M*(Berr*a) := hh
      _=D*a := by dsimp [D]; ring
  have hSmallτ : Cτ*τ≤(1:ℝ)/8 := by
    calc
      Cτ*τ=(Cτ*C)*|s| := by dsimp [τ]; ring
      _≤(Cτ*C+1)*|s| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg s)
      _≤(1:ℝ)/8 := by
        rw [mul_comm]
        exact ((lt_div_iff₀ hτpos).mp hsτ).le
  have hSmallε : Cε*(η+τ*0)≤(1:ℝ)/8 := by
    rw [mul_zero,add_zero]
    calc
      Cε*η≤Cε*(D*a) := mul_le_mul_of_nonneg_left hEta hCε
      _≤Cε*(D*|s|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haS hD) hCε
      _=(Cε*D)*|s| := by ring
      _≤(Cε*D+1)*|s| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg s)
      _≤(1:ℝ)/8 := by
        rw [mul_comm]
        exact ((lt_div_iff₀ hεpos).mp hsε).le
  let ℰ := 4*(∫ θ : S,Erow θ ∂ω)+Cstar*(η+τ*0)^2
  have hCmpS := hCmp (K s) (K s) hK hK hConv hEven hEven hHalf hTop hHalf hTop
    (qs s) (hqM s) τ 0 hτ (fun θ => by simp) (hNorm s hsSmall) hSmallτ hSmallε
  have hGap : b/(μ.real (K s))-b/T≤ℰ := hCmpS.2.1
  have hInt : 0≤∫ θ : S,Erow θ ∂ω := integral_nonneg (fun θ =>
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)))
      (integral_nonneg (fun _ => sq_nonneg _)))
  have hηsq : η^2=(∫ θ : S,Erow θ ∂ω) := Real.sq_sqrt hInt
  have hℰEq : ℰ=(4+Cstar)*η^2 := by
    change 4*(∫ θ : S,Erow θ ∂ω)+Cstar*(η+τ*0)^2=_
    rw [← hηsq,mul_zero,add_zero]
    ring
  have hℰBound : ℰ≤Fbound*a^2 := by
    rw [hℰEq]
    calc
      (4+Cstar)*η^2≤(4+Cstar)*(D*a)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hEta 2)
          (add_nonneg (by norm_num) hCstar)
      _=Fbound*a^2 := by dsimp [Fbound]; ring
  have hSqrt : Real.sqrt ℰ≤Real.sqrt Fbound*a := by
    calc
      _≤Real.sqrt (Fbound*a^2) := Real.sqrt_le_sqrt hℰBound
      _=Real.sqrt Fbound*a := by rw [Real.sqrt_mul hFbound,Real.sqrt_sq ha]
  have haSq : a^2≤a := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left haOne ha).trans_eq (mul_one _)
  have hℰLin : ℰ≤Fbound*a :=
    hℰBound.trans (mul_le_mul_of_nonneg_left haSq hFbound)
  obtain ⟨hGain0,hGain⟩ :=
    (manuscript_actual_original_turan_value_and_gain_comparable
      (K s) hK hConv hEven hHalf hTop).2.2 ℰ hGap
  refine ⟨hGain0,?_ ,?_⟩
  · calc
      T/(μ.real (K s))-1≤M^2*ℰ := hGain
      _≤M^2*(Fbound*a^2) := mul_le_mul_of_nonneg_left hℰBound (sq_nonneg _)
      _=(M^2*Fbound)*|s|^(2*(k+1)) := by
        dsimp [a]
        rw [Nat.mul_comm 2 (k+1),pow_mul]
        ring
  · intro f hf hMass
    have hDist := hCmpS.2.2 f hf hMass
    exact hDist.trans (by
      change V*(Real.sqrt ℰ+ℰ)≤(V*(Real.sqrt Fbound+Fbound))*a
      calc
        _≤V*(Real.sqrt Fbound*a+Fbound*a) :=
          mul_le_mul_of_nonneg_left (add_le_add hSqrt hℰLin) hV
        _=_ := by ring)

end TuranConvex
