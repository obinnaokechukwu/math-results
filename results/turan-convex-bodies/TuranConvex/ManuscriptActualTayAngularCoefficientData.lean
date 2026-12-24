module

public import TuranConvex.ManuscriptActualTayAmbientPhaseAmplitudeAngularJets
public import TuranConvex.ManuscriptRealExpParamCoeffAngularJets
public import TuranConvex.ManuscriptActualTayGaussAndDeterminantParity
public import TuranConvex.ManuscriptTayFrequencyCoefficientAffineScaleGerm
public import TuranConvex.ManuscriptActualFiniteLatitudePhaseDefectJointSmooth
public import TuranConvex.ManuscriptActualFinitePolynomialBoundaryAmplitudeSmooth
public import TuranConvex.ManuscriptExpJointCoeffSmoothFibres
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set Filter Metric MeasureTheory
open scoped BigOperators ContDiff Topology

namespace TuranConvex

/-- Actual angular Taylor rows, with the literal real frequency coefficient
at s=0, uniform polynomial degree, antipodal parity, and the genuine
latitude vanishing bound. The degree, bound and coefficient are all
for the same physical phase/amplitude germs. -/
public theorem manuscript_actual_tay_angular_coefficient_data
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m,s^(j.val+1)*p j x
    let X := fun (s : ℝ) (w : E) => w+∑ j : Fin m,s^(j.val+1) • Y j w
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    ∃ b a : E → E → ℝ → ℝ,
      (∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ θ w : S,
        let n := (innerSL ℝ w.val).toLinearMap
        let tangentProj := (LinearMap.id : E →ₗ[ℝ] E)-n.smulRight w.val
        let M := ((fderiv ℝ (X s) w.val).toLinearMap.comp tangentProj)+n.smulRight w.val
        b θ.val w.val s=inner ℝ θ.val (X s w.val)/h s θ.val ∧
        a θ.val w.val s=h s θ.val*(μ.real (K s))⁻¹*inner ℝ θ.val w.val*M.det) ∧
      ∀ j p : ℕ, ∃ N : ℕ, ∃ C≥0, ∀ θ : S,
        ∃ Q : MvPolynomial (Fin (d+1)) ℝ,
        Q.totalDegree≤N ∧
        (∀ w : S,
          manuscriptExpParamCoeff (b θ.val w.val) (fun s => Complex.ofReal (a θ.val w.val s)) j p 0 =
            Complex.ofReal (MvPolynomial.eval w.val.ofLp Q)) ∧
        (∀ w : E, ‖w‖=1 → MvPolynomial.eval (-w).ofLp Q =
          (-1:ℝ)^(p+1)*MvPolynomial.eval w.ofLp Q) ∧
        (∀ η : E, ‖η‖=1 → inner ℝ θ.val η=0 → ∀ y z : ℝ,
          z^2=1-y^2 → ‖y • θ.val+z • η‖=1 →
          |MvPolynomial.eval (y • θ.val+z • η).ofLp Q|≤C*(1-y^2)^p) := by
  intro E S μ p G Y h X K
  obtain ⟨b,a,hb,ha,δ,hδ,hLoc⟩ :=
    manuscript_actual_tay_ambient_phase_amplitude_angular_jets d m P he
  obtain ⟨B,hB,hPhase⟩ :=
    manuscript_actual_finite_latitude_phase_defect_joint_smooth (d+1) m P he
  obtain ⟨A,hA,δA,hδA,hAmp⟩ :=
    manuscript_actual_finite_polynomial_boundary_amplitude_smooth d m P he
  obtain ⟨δH,hδH,hHeight⟩ :=
    manuscript_actual_finite_polynomial_support_height_bounds (d+1) m P he
  let V := E×E×ℝ×ℝ
  let AA : ℝ×V→ℂ := fun u => Complex.ofReal
    (A (u.1,u.2.1,u.2.2.2.1 • u.2.1+u.2.2.2.2 • u.2.2.1))
  have hAA (n : ℕ) : ContDiff ℝ n AA := by
    have hθ : ContDiff ℝ n (fun u : ℝ×V => u.2.1) := contDiff_fst.comp contDiff_snd
    have hη : ContDiff ℝ n (fun u : ℝ×V => u.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hy : ContDiff ℝ n (fun u : ℝ×V => u.2.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hz : ContDiff ℝ n (fun u : ℝ×V => u.2.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hw := (hy.smul hθ).add (hz.smul hη)
    exact Complex.ofRealCLM.contDiff.comp ((hA n).comp
      (contDiff_fst.prodMk (hθ.prodMk hw)))
  let K₀ : Set (ℝ×V) := ({0}:Set ℝ) ×ˢ
    (closedBall (0:E) 1 ×ˢ (closedBall (0:E) 1 ×ˢ
      (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)))
  have hK₀ : IsCompact K₀ := isCompact_singleton.prod
    ((isCompact_closedBall (0:E) 1).prod
      ((isCompact_closedBall (0:E) 1).prod (isCompact_Icc.prod isCompact_Icc)))
  refine ⟨b,a,⟨δ,hδ,hLoc⟩,?_⟩
  intro j q
  have hJet := manuscript_real_exp_param_coeff_angular_jets hb ha j q
  obtain ⟨N,hN⟩ := hJet.uniform_degree 0
  have hJ := manuscript_exp_joint_coeff_smooth_fibres B AA hB hAA j
  obtain ⟨C,hC⟩ := hK₀.exists_bound_of_continuousOn (hJ.1 q 0).continuous.continuousOn
  refine ⟨N,max C 0,le_max_right _ _,fun θ => ?_⟩
  obtain ⟨Q,hQ,hPoly⟩ := hN θ.val
  have hEval (w : S) : manuscriptExpParamCoeff (b θ.val w.val)
      (fun s => Complex.ofReal (a θ.val w.val s)) j q 0 =
        Complex.ofReal (MvPolynomial.eval w.val.ofLp Q) := by
    have hg := (manuscript_actual_exp_param_complex_coeff_real_germ hb ha θ.val
      w.val.ofLp (by trivial) j q).eq_of_nhds
    have hP := hPoly w.val.ofLp (by trivial)
    rw [iteratedDeriv_zero] at hP
    exact hg.trans (congrArg Complex.ofReal hP.symm)
  refine ⟨Q,hQ,hEval,?_,?_⟩
  · intro w hw
    let w₁ : S := ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩
    let w₂ : S := ⟨-w,mem_sphere_zero_iff_norm.mpr (by simpa using hw)⟩
    have hG1 : b θ.val (-w)=ᶠ[𝓝 (0:ℝ)] (fun s => 0+(-1:ℝ)*b θ.val w s) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with s hs
      have hs' : |s|<δ := by simpa [Metric.mem_ball,Real.dist_eq] using hs
      have hX := (manuscript_actual_tay_gauss_and_determinant_parity d m P he s w).1
      have H₁ := (hLoc s hs' θ w₁).1
      have H₂ := (hLoc s hs' θ w₂).1
      change b θ.val (-w) s=_
      rw [H₂,H₁,hX,inner_neg_right,neg_div,neg_one_mul,zero_add]
    have hG2 : (fun s => Complex.ofReal (a θ.val (-w) s))=ᶠ[𝓝 (0:ℝ)]
        (fun s => (-1:ℂ)*Complex.ofReal (a θ.val w s)) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with s hs
      have hs' : |s|<δ := by simpa [Metric.mem_ball,Real.dist_eq] using hs
      have hM := (manuscript_actual_tay_gauss_and_determinant_parity d m P he s w).2
      have H₁ := (hLoc s hs' θ w₁).2
      have H₂ := (hLoc s hs' θ w₂).2
      rw [H₂,H₁]
      let R := fun z : E => (innerSL ℝ z).toLinearMap.smulRight z
      let M := fun z : E => ((fderiv ℝ (X s) z).toLinearMap.comp
        ((LinearMap.id : E →ₗ[ℝ] E)-R z))+R z
      have hM' : M (-w)=M w := hM
      change Complex.ofReal (h s θ.val*(μ.real (K s))⁻¹*inner ℝ θ.val (-w)*(M (-w)).det)=
        (-1:ℂ)*Complex.ofReal (h s θ.val*(μ.real (K s))⁻¹*inner ℝ θ.val w*(M w).det)
      simp only [inner_neg_right]
      -- The identical augmented determinant at the antipode.
      rw [hM']
      simp [mul_neg]
    have H := manuscript_tay_frequency_coeff_affine_scale_germ
      (b θ.val (-w)) (b θ.val w) (fun s => Complex.ofReal (a θ.val (-w) s))
      (fun s => Complex.ofReal (a θ.val w s)) 0 (-1) (-1) hG1 hG2 j q
    rw [hEval w₂,hEval w₁] at H
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_pow,pow_succ]
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using H
  · intro η hη hperp y z hz hw
    let w := y • θ.val+z • η
    let wS : S := ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩
    have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    have hNonneg : 0≤1-y^2 := by rw [← hz]; positivity
    have hy : y∈Icc (-1:ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg z]
    have hzI : z∈Icc (-1:ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg y]
    let r := min δ (min δA δH)
    have hr : 0<r := lt_min hδ (lt_min hδA hδH)
    have hBg : b θ.val w=ᶠ[𝓝 (0:ℝ)]
        (fun s => y+(1-y^2)*B (s,θ.val,η,y,z)) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with s hs
      have hs' : |s|<r := by simpa [Metric.mem_ball,Real.dist_eq] using hs
      have hsδ := hs'.trans_le (min_le_left _ _)
      have hsH := hs'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact ((hLoc s hsδ θ wS).1).trans
        (hPhase s θ.val η y z hθ hperp hz (hHeight s hsH θ.val hθ).1)
    have hAg : (fun s => Complex.ofReal (a θ.val w s))=ᶠ[𝓝 (0:ℝ)]
        (fun s => (1:ℂ)*AA (s,θ.val,η,y,z)) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with s hs
      have hs' : |s|<r := by simpa [Metric.mem_ball,Real.dist_eq] using hs
      have hsδ := hs'.trans_le (min_le_left _ _)
      have hsA := hs'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have H := ((hLoc s hsδ θ wS).2).trans (hAmp s hsA θ wS).symm
      simpa [AA,w] using congrArg Complex.ofReal H
    have H := manuscript_tay_frequency_coeff_affine_scale_germ
      (b θ.val w) (fun s => B (s,θ.val,η,y,z))
      (fun s => Complex.ofReal (a θ.val w s)) (fun s => AA (s,θ.val,η,y,z))
      y (1-y^2) 1 hBg hAg j q
    rw [hEval wS,mul_one,← hJ.2 q 0 (θ.val,η,y,z)] at H
    have hMem : (0,θ.val,η,y,z)∈K₀ := by
      exact ⟨rfl,mem_closedBall_zero_iff.mpr hθ.le,mem_closedBall_zero_iff.mpr hη.le,hy,hzI⟩
    have hNorm := congrArg (fun v : ℂ => ‖v‖) H
    simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_pow,abs_of_nonneg hNonneg] at hNorm
    rw [hNorm]
    exact (mul_le_mul_of_nonneg_left ((hC _ hMem).trans (le_max_left _ _))
      (pow_nonneg hNonneg q)).trans_eq (mul_comm _ _)

end TuranConvex
