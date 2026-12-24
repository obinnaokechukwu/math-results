module

public import TuranConvex.ManuscriptActualTayBoundaryJetFrequencyRows
public import TuranConvex.ManuscriptActualTayAngularCoefficientData
public import TuranConvex.ManuscriptTayActualTransverseAverageBound
public import TuranConvex.ManuscriptTayActualAngularRowToMeasuredLatitude
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Set Filter Metric MeasureTheory Polynomial
open scoped BigOperators Topology

namespace TuranConvex

/-- Exact actual latitude frequency-polynomial formula for
each original ordinary Taylor jet of the normalized Fourier
profile. The single family of real univariate polynomials
has fixed degree bound independent of observation direction
and of t; its measured parity and endpoint vanishing are
proved by the true angular coefficient data. -/
public theorem manuscript_actual_tay_measured_latitude_jet
    (d m : ℕ) (hd : 0<d) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let _U := ℝ × E × E
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let _X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∀ j : ℕ, ∃ N : ℕ, ∀ θ : S, ∃ F : Fin (j+1)→Polynomial ℝ,
      (∀ p, (F p).natDegree≤N) ∧
      (∃ Q₀ : Polynomial ℝ, 2*Q₀.natDegree≤N ∧
        ∀ y : ℝ, (F 0).eval y=y*Q₀.eval (y^2)) ∧
      (∀ p y, (F p).eval (-y)=(-1:ℝ)^(p.val+1)*(F p).eval y) ∧
      (∀ p, ∃ C≥0, ∀ y∈Ioo (-1:ℝ) 1, |(F p).eval y|≤C*(1-y^2)^p.val) ∧
      ∀ t : ℝ, t≠0 →
        let z := Complex.I*Complex.ofReal (-t)
        iteratedDeriv j (fun u => ψ u t θ) 0=
          (Complex.I/Complex.ofReal t)*
            ∑ p : Fin (j+1),z^p.val*(∫ y in (-1:ℝ)..1,
              Complex.ofReal ((1-y^2)^((((d-1:ℕ):ℝ)-1)/2))*
                (Complex.exp (z*Complex.ofReal y)*Complex.ofReal ((F p).eval y))) := by
  intro E S μ U p G h X K ψ j
  obtain ⟨q,a,_,⟨δ,hδ,hRows⟩,hJet⟩ :=
    manuscript_actual_tay_boundary_jet_frequency_rows d m P he
  obtain ⟨b,c,⟨δ₁,hδ₁,hPhysical⟩,hData⟩ :=
    manuscript_actual_tay_angular_coefficient_data d m P he
  have hN₀ (p : Fin (j+1)) := hData j p.val
  choose N hN using hN₀
  let M := Finset.univ.sup N
  refine ⟨2*(M+1)+1,fun θ => ?_⟩
  have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
  have hD : 2≤d+1 := by omega
  let W := LinearMap.ker ((innerSL ℝ θ.val).toLinearMap)
  let S₁ := sphere (0:W) 1
  let ν := (volume : Measure W).toSphere
  have hRank : Module.finrank ℝ W=d := by
    have H := (manuscript_spherical_axis_tangent_haar θ.val hθ).1
    simpa [W,E] using Nat.add_right_cancel (show Module.finrank ℝ W+1=d+1 by simpa [W,E] using H)
  have hQ (p : Fin (j+1)) := hN p
  choose C hC hQC using hQ
  choose Q hQdeg hCoeff hParity hBound using fun p : Fin (j+1) => hQC p θ
  have hF (p : Fin (j+1)) :=
    manuscript_tay_actual_transverse_parity_average (d+1) p.val (Q p) θ.val hθ (hParity p)
  choose F hFdeg hAverage hFParity hFOdd using hF
  refine ⟨F,?_,?_,hFParity,?_,?_⟩
  · intro p
    have hM : N p≤M := Finset.le_sup (f:=N) (Finset.mem_univ p)
    have hQ₀ := hQdeg p
    have hF₀ := hFdeg p
    omega
  · obtain ⟨B,hB,hEq⟩ := hFOdd (0:Fin (j+1)) (by norm_num)
    have hM : N (0:Fin (j+1))≤M := Finset.le_sup (f:=N) (Finset.mem_univ _)
    have hQ₀ := hQdeg (0:Fin (j+1))
    refine ⟨B,by omega,fun y => ?_⟩
    rw [hEq]
    simp [Polynomial.eval_comp]
  · intro p
    refine ⟨C p*ν.real univ,mul_nonneg (hC p) ENNReal.toReal_nonneg,?_⟩
    intro y hy
    have hRadScale : 0≤1-y^2 := by
      have hh : 0<(1-y)*(1+y) :=
        mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1])
      nlinarith only [hh]
    rw [hAverage p y hRadScale]
    exact manuscript_tay_actual_transverse_average_bound (d+1) p.val (Q p) θ.val hθ
      (C p) (hBound p) y hy
  · intro t ht z
    let r := min δ δ₁
    have hr : 0<r := lt_min hδ hδ₁
    have hReal (p : Fin (j+1)) (w : S) :
        manuscriptExpParamCoeff (fun u => q (u,θ.val,w.val))
          (fun u => Complex.ofReal (a (u,θ.val,w.val))) j p.val 0 =
          Complex.ofReal (MvPolynomial.eval w.val.ofLp (Q p)) := by
      have hb : (fun u => q (u,θ.val,w.val))=ᶠ[𝓝 (0:ℝ)] b θ.val w.val := by
        filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with s hs
        have hs' : |s|<r := by simpa [Metric.mem_ball,Real.dist_eq] using hs
        exact ((hRows s (hs'.trans_le (min_le_left _ _)) θ).1 w.val).trans
          ((hPhysical s (hs'.trans_le (min_le_right _ _)) θ w).1).symm
      have ha : (fun u => Complex.ofReal (a (u,θ.val,w.val)))=ᶠ[𝓝 (0:ℝ)]
          (fun u => Complex.ofReal (c θ.val w.val u)) := by
        filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with s hs
        have hs' : |s|<r := by simpa [Metric.mem_ball,Real.dist_eq] using hs
        exact congrArg Complex.ofReal (((hRows s (hs'.trans_le (min_le_left _ _)) θ).2 w).trans
          ((hPhysical s (hs'.trans_le (min_le_right _ _)) θ w).2).symm)
      exact ((manuscript_exp_param_coeff_congr_germ hb ha j p.val).eq_of_nhds).trans
        (hCoeff p w)
    let g := fun (p : Fin (j+1)) (w : S) =>
      Complex.exp (z*Complex.ofReal (inner ℝ θ.val w.val))*
        Complex.ofReal (MvPolynomial.eval w.val.ofLp (Q p))
    let σ := μ.toSphere
    have hInt (p : Fin (j+1)) : Integrable (g p) σ := by
      have hPoly (P : MvPolynomial (Fin (d+1)) ℝ) :
          Continuous (fun x : E => MvPolynomial.eval x.ofLp P) := by
        induction P using MvPolynomial.induction_on with
        | C c => simpa only [MvPolynomial.eval_C] using
            (continuous_const : Continuous (fun _ : E => c))
        | add P Q hP hQ =>
            have hEq : (fun x : E => MvPolynomial.eval x.ofLp (P+Q)) =
                (fun x : E => MvPolynomial.eval x.ofLp P) +
                  (fun x : E => MvPolynomial.eval x.ofLp Q) := by
              funext x
              rw [map_add,Pi.add_apply]
            rw [hEq]
            exact hP.add hQ
        | mul_X P i hP =>
            have hEq : (fun x : E => MvPolynomial.eval x.ofLp (P*MvPolynomial.X i)) =
                (fun x : E => MvPolynomial.eval x.ofLp P) *
                  ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) := by
              funext x
              rw [map_mul,MvPolynomial.eval_X,Pi.mul_apply,PiLp.proj_apply]
            rw [hEq]
            exact hP.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      have hG : Continuous (g p) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_subtypeVal)))).mul
          (Complex.continuous_ofReal.comp ((hPoly (Q p)).comp continuous_subtypeVal))
      let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
      exact hG.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    have hJet₀ := hJet j θ t ht
    rw [hJet₀]
    apply congrArg (fun x : ℂ => (Complex.I/Complex.ofReal t)*x)
    have hFun (w : S) :
        Complex.exp (z*Complex.ofReal (inner ℝ θ.val w.val))*
          (∑ p ∈ Finset.range (j+1),z^p*
            manuscriptExpParamCoeff (fun u => q (u,θ.val,w.val))
              (fun u => Complex.ofReal (a (u,θ.val,w.val))) j p 0)=
          ∑ p : Fin (j+1),z^p.val*g p w := by
      rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [hReal p w]
      dsimp [g]
      ring
    change (∫ w : S, Complex.exp (z*Complex.ofReal (inner ℝ θ.val w.val))*
      (∑ p ∈ Finset.range (j+1),z^p*
        manuscriptExpParamCoeff (fun u => q (u,θ.val,w.val))
          (fun u => Complex.ofReal (a (u,θ.val,w.val))) j p 0) ∂σ)=_
    calc
      _ = ∫ w : S, (∑ p : Fin (j+1),z^p.val*g p w) ∂σ :=
        integral_congr_ae (ae_of_all _ hFun)
      _ = _ := by
        rw [integral_finsetSum Finset.univ (fun p _ => (hInt p).const_mul (z^p.val))]
        apply Finset.sum_congr rfl
        intro p _
        rw [integral_const_mul]
        congr 1
        have H := manuscript_tay_actual_angular_row_to_measured_latitude (d+1) hD
          θ.val hθ (Q p) (F p) z (hAverage p)
        have hRank' : Module.finrank ℝ
            (LinearMap.ker ((innerSL ℝ θ.val).toLinearMap))=d := hRank
        change (∫ w : S,g p w ∂σ)=
          ∫ y in (-1:ℝ)..1,
            Complex.ofReal ((1-y^2)^((((Module.finrank ℝ
              (LinearMap.ker ((innerSL ℝ θ.val).toLinearMap))-1:ℕ):ℝ)-1)/2))*
                (Complex.exp (z*Complex.ofReal y)*Complex.ofReal ((F p).eval y)) at H
        rw [hRank'] at H
        exact H

end TuranConvex
