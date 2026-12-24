module

public import TuranConvex.ManuscriptActualTayGaussNumeratorAmbientRows
public import TuranConvex.ManuscriptActualFinitePolynomialBoundaryDeterminantJointPolynomial
public import TuranConvex.ManuscriptActualFinitePolynomialVolumeInverseSmooth
public import TuranConvex.ManuscriptActualFinitePolynomialSupportHeightBounds
public import TuranConvex.ManuscriptPositiveSmoothFloor
public import TuranConvex.ManuscriptTayAmbientPolynomialAngularJetRing
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Metric MeasureTheory
open scoped BigOperators ContDiff

namespace TuranConvex

/-- The actual physical phase and amplitude satisfy the original
historical AngularJetPolynomials predicate. The exact finite
ambient numerator and determinant give the genuine generators;
the existing real recurrence and uniform degree theorem then apply. -/
public theorem manuscript_actual_tay_ambient_phase_amplitude_angular_jets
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
    let _evR := fun (θ w : E) => MvPolynomial.eval
      (fun i : Bool×Fin (d+1) => if i.1 then w.ofLp i.2 else θ.ofLp i.2)
    let W : Set (Fin (d+1)→ℝ) := Set.univ
    ∃ b a : E → E → ℝ → ℝ,
      ManuscriptAngularJetPolynomials W (fun θ w => b θ (WithLp.toLp 2 w)) ∧
      ManuscriptAngularJetPolynomials W (fun θ w => a θ (WithLp.toLp 2 w)) ∧
      ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ θ w : S,
        let n := (innerSL ℝ w.val).toLinearMap
        let tangentProj := (LinearMap.id : E →ₗ[ℝ] E)-n.smulRight w.val
        let M := ((fderiv ℝ (X s) w.val).toLinearMap.comp tangentProj)+n.smulRight w.val
        b θ.val w.val s=inner ℝ θ.val (X s w.val)/h s θ.val ∧
        a θ.val w.val s=h s θ.val*(μ.real (K s))⁻¹*inner ℝ θ.val w.val*M.det := by
  intro E S μ p G Y h X K evR W
  classical
  obtain ⟨L,N,hL,_,hNum⟩ :=
    manuscript_actual_tay_gauss_numerator_ambient_rows (d+1) m P
  obtain ⟨Mpoly,δM,hδM,hM⟩ :=
    manuscript_actual_finite_polynomial_boundary_determinant_joint_polynomial d m P
  obtain ⟨v,hv,δV,hδV,hV⟩ :=
    manuscript_actual_finite_polynomial_volume_inverse_smooth d m P he
  obtain ⟨δH,hδH,hH⟩ := manuscript_actual_finite_polynomial_support_height_bounds (d+1) m P he
  obtain ⟨hPos,hExact,hSmooth⟩ := manuscript_positive_smooth_floor_data (1/4)
    (by norm_num : (0:ℝ)<1/4)
  let H := fun (s : ℝ) (θ : E) => manuscriptPositiveSmoothFloor (1/4) (h s θ)
  have hh (θ : E) (n : ℕ) : ContDiff ℝ n (fun s : ℝ => h s θ) :=
    contDiff_const.add (ContDiff.sum (fun j _ => (contDiff_id.pow (j.val+1)).mul contDiff_const))
  have hHS (θ : E) (n : ℕ) : ContDiff ℝ n (fun s : ℝ => H s θ) :=
    (hSmooth n).comp (hh θ n)
  let B0 := fun (θ : E) (s : ℝ) => 1/H s θ
  let B1 := fun (θ : E) (j : Fin m) (s : ℝ) => s^(j.val+1)/H s θ
  let A0 := fun (θ : E) (j : Fin (Mpoly.natDegree+1)) (s : ℝ) => h s θ*v s*s^j.val
  have hB0 (θ : E) (n : ℕ) : ContDiff ℝ n (B0 θ) :=
    contDiff_const.div (hHS θ n) (fun s => (hPos (h s θ)).ne')
  have hB1 (θ : E) (j : Fin m) (n : ℕ) : ContDiff ℝ n (B1 θ j) :=
    (contDiff_id.pow (j.val+1)).div (hHS θ n) (fun s => (hPos (h s θ)).ne')
  have hA0 (θ : E) (j : Fin (Mpoly.natDegree+1)) (n : ℕ) :
      ContDiff ℝ n (A0 θ j) := ((hh θ n).mul (hv n)).mul (contDiff_id.pow j.val)
  let basisA := fun j : Fin (Mpoly.natDegree+1) =>
    L * MvPolynomial.rename (fun i : Fin (d+1) => (true,i)) (Mpoly.coeff j.val)
  let b := fun (θ w : E) (s : ℝ) =>
    B0 θ s*evR θ w L+∑ j : Fin m,B1 θ j s*evR θ w (N j)
  let a := fun (θ w : E) (s : ℝ) =>
    ∑ j : Fin (Mpoly.natDegree+1), A0 θ j s*evR θ w (basisA j)
  refine ⟨b,a,?_,?_,?_⟩
  · have H0 := manuscript_tay_ambient_separated_angular_jet W
      (fun θ : E => θ.ofLp) B0 L (fun θ n => (hB0 θ n).contDiffAt)
    have H1 := manuscript_angular_jet_polynomials_finset_sum W
      (Finset.univ : Finset (Fin m))
      (fun j θ w s => B1 θ j s*MvPolynomial.eval
        (fun i : Bool×Fin (d+1) => if i.1 then w i.2 else θ.ofLp i.2) (N j))
      (fun j _ => manuscript_tay_ambient_separated_angular_jet W
        (fun θ : E => θ.ofLp) (fun θ => B1 θ j) (N j)
        (fun θ n => (hB1 θ j n).contDiffAt))
    exact H0.add H1
  · exact manuscript_angular_jet_polynomials_finset_sum W
      (Finset.univ : Finset (Fin (Mpoly.natDegree+1)))
      (fun j θ w s => A0 θ j s*MvPolynomial.eval
        (fun i : Bool×Fin (d+1) => if i.1 then w i.2 else θ.ofLp i.2) (basisA j))
      (fun j _ => manuscript_tay_ambient_separated_angular_jet W
        (fun θ : E => θ.ofLp) (fun θ => A0 θ j) (basisA j)
        (fun θ n => (hA0 θ j n).contDiffAt))
  · let δ := min δM (min δV δH)
    refine ⟨δ,lt_min hδM (lt_min hδV hδH),?_⟩
    intro s hs θ w n tangentProj M
    have hsM := hs.trans_le (min_le_left _ _)
    have hsRest := hs.trans_le (min_le_right _ _)
    have hsV := hsRest.trans_le (min_le_left _ _)
    have hsH := hsRest.trans_le (min_le_right _ _)
    have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    have hFloor : H s θ.val=h s θ.val :=
      hExact _ (by linarith only [(hH s hsH θ.val hθ).1])
    constructor
    · change (1/H s θ.val)*evR θ.val w.val L+
        (∑ j : Fin m,(s^(j.val+1)/H s θ.val)*evR θ.val w.val (N j))=_
      rw [hFloor,hNum,add_div,Finset.sum_div,one_div]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro j _
        ring
    · have hBasis (j : Fin (Mpoly.natDegree+1)) :
          evR θ.val w.val (basisA j)=
            inner ℝ θ.val w.val*MvPolynomial.eval w.val.ofLp (Mpoly.coeff j.val) := by
        change evR θ.val w.val (L*MvPolynomial.rename (fun i : Fin (d+1) => (true,i))
          (Mpoly.coeff j.val))=_
        rw [map_mul,hL]
        congr 1
        change MvPolynomial.eval _ (MvPolynomial.rename _ (Mpoly.coeff j.val))=_
        rw [MvPolynomial.eval_rename]
        rfl
      have hEval : Mpoly.eval₂ (MvPolynomial.eval w.val.ofLp) s =
          ∑ j : Fin (Mpoly.natDegree+1),
            MvPolynomial.eval w.val.ofLp (Mpoly.coeff j.val)*s^j.val := by
        let evS := Polynomial.eval₂RingHom (MvPolynomial.eval w.val.ofLp) s
        have H' := congrArg evS Mpoly.as_sum_range_C_mul_X_pow
        calc
          Mpoly.eval₂ (MvPolynomial.eval w.val.ofLp) s =
              ∑ j ∈ Finset.range (Mpoly.natDegree+1),
                MvPolynomial.eval w.val.ofLp (Mpoly.coeff j)*s^j := by
            simpa only [evS,map_sum,map_mul,map_pow,Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_C,Polynomial.eval₂_X] using H'
          _ = _ := Finset.sum_range (fun j => MvPolynomial.eval w.val.ofLp (Mpoly.coeff j)*s^j)
      change (∑ j : Fin (Mpoly.natDegree+1),
        A0 θ.val j s*evR θ.val w.val (basisA j))=_
      rw [← hM s hsM w,← hV s hsV,hEval,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hBasis]
      dsimp only [A0]
      ring

end TuranConvex
