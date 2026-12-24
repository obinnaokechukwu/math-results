module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptJointBivariatePoleQuotient
import TuranConvex.ManuscriptActualPolynomialGaussNumeratorMonomials
import TuranConvex.ManuscriptActualPolynomialNormalHasFDerivAt
import TuranConvex.ManuscriptActualPolynomialNormalTangentRows
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- One single joint ambient polynomial gives the true pole residue for
ALL orthonormal latitude frames. The two pole roots and derivatives are
specialized only at the end, so this coefficient stays jointly smooth
in the compact θ,η variables and remains defined at radial scale zero. -/
public theorem manuscript_actual_gauss_phase_joint_parameter_latitude_factor
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ x : Fin d → ℝ, MvPolynomial.eval (fun i => -x i) P = MvPolynomial.eval x P) :
    let E := EuclideanSpace ℝ (Fin d)
    let R := MvPolynomial (Bool × Fin d) ℝ
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let G := compareShapeVariation_polynomialTangentGradient d P
    let L := fun x : E => p x • x+G x
    let vals := fun (θ η : E) (j : Bool × Fin d) => if j.1 then η.ofLp j.2 else θ.ofLp j.2
    let e := fun (θ η : E) (y z : ℝ) => (Polynomial.evalRingHom z).comp
      (Polynomial.mapRingHom ((Polynomial.evalRingHom y).comp
        (Polynomial.mapRingHom (MvPolynomial.eval (vals θ η)))))
    ∃ B : Polynomial (Polynomial R), ∀ (θ η : E), ‖θ‖=1 → inner ℝ θ η=0 →
      ∀ y z : ℝ, z^2=1-y^2 →
        inner ℝ θ (L (y • θ+z • η))-p θ*y=(1-y^2)*e θ η y z B := by
  intro E R p G L vals e
  let I := Unit ⊕ (Bool × Fin d)
  let X := fun x : E => (1+p x) • x+G x
  let coord := fun (s : ℝ) (u x : E) (i : I) => match i with
    | .inl _ => s
    | .inr (false,j) => u.ofLp j
    | .inr (true,j) => x.ofLp j
  obtain ⟨N,hN⟩ := manuscript_actual_polynomial_gauss_numerator_monomials d P
  let C₁ := Polynomial.C (R := R)
  let C₂ := Polynomial.C (R := Polynomial R)
  let Y := C₂ (Polynomial.X : Polynomial R)
  let Z := (Polynomial.X : Polynomial (Polynomial R))
  let bθ := fun j : Fin d => (MvPolynomial.X (false,j) : R)
  let bη := fun j : Fin d => (MvPolynomial.X (true,j) : R)
  let qθ := (MvPolynomial.rename (fun j => (false,j)) P : R)
  let cs := fun i : I => match i with
    | .inl _ => 1
    | .inr (false,j) => C₂ (C₁ (bθ j))
    | .inr (true,j) => C₂ (C₁ (bθ j))*Y+C₂ (C₁ (bη j))*Z
  let F := MvPolynomial.eval₂Hom (C₂.comp (C₁.comp MvPolynomial.C)) cs N-C₂ (C₁ (1+qθ))*Y
  refine ⟨manuscriptJointBivariatePoleQuotient F,?_⟩
  intro θ η hθ hη y z hz
  let ev := e θ η
  let ρ : R →+* ℝ := MvPolynomial.eval (vals θ η)
  have hC (y z : ℝ) (r : R) : ev y z (C₂ (C₁ r))=ρ r := by
    change ((C₂ (C₁ r)).map ((Polynomial.evalRingHom y).comp
      (Polynomial.mapRingHom ρ))).eval z=ρ r
    rw [Polynomial.map_C,Polynomial.eval_C]
    change ((C₁ r).map ρ).eval y=ρ r
    rw [Polynomial.map_C,Polynomial.eval_C]
  have hY (y z : ℝ) : ev y z Y=y := by
    change ((C₂ Polynomial.X).map ((Polynomial.evalRingHom y).comp
      (Polynomial.mapRingHom ρ))).eval z=y
    rw [Polynomial.map_C,Polynomial.eval_C]
    change ((Polynomial.X : Polynomial R).map ρ).eval y=y
    rw [Polynomial.map_X,Polynomial.eval_X]
  have hZ (y z : ℝ) : ev y z Z=z := by
    change ((Polynomial.X : Polynomial (Polynomial R)).map ((Polynomial.evalRingHom y).comp
      (Polynomial.mapRingHom ρ))).eval z=z
    rw [Polynomial.map_X,Polynomial.eval_X]
  have hθP : ρ qθ=p θ := by
    change MvPolynomial.eval (vals θ η) (MvPolynomial.rename (fun j => (false,j)) P)=_
    rw [MvPolynomial.eval_rename]
    rfl
  have hF (y z : ℝ) : ev y z F =
      inner ℝ (X (y • θ+z • η)) θ-(1+p θ)*y := by
    have hv : (fun i => ev y z (cs i))=coord 1 θ (y • θ+z • η) := by
      funext i
      rcases i with _ | ⟨b,j⟩
      · exact (ev y z).map_one
      · cases b
        · rw [show cs (.inr (false,j))=C₂ (C₁ (bθ j)) from rfl,hC]
          exact MvPolynomial.eval_X (f := vals θ η) (false,j)
        · change ev y z (C₂ (C₁ (bθ j))*Y+C₂ (C₁ (bη j))*Z) =
            (y • θ+z • η).ofLp j
          have hθj : ρ (bθ j)=θ.ofLp j :=
            MvPolynomial.eval_X (f := vals θ η) (false,j)
          have hηj : ρ (bη j)=η.ofLp j :=
            MvPolynomial.eval_X (f := vals θ η) (true,j)
          have hCoords : (y • θ+z • η).ofLp =
              (fun l : Fin d => y*θ.ofLp l+z*η.ofLp l) := calc
            (y • θ+z • η).ofLp = (y • θ).ofLp+(z • η).ofLp :=
              WithLp.ofLp_add 2 (y • θ) (z • η)
            _ = y • θ.ofLp+(z • η).ofLp :=
              congrArg (fun v : Fin d → ℝ => v+(z • η).ofLp) (WithLp.ofLp_smul 2 y θ)
            _ = y • θ.ofLp+z • η.ofLp :=
              congrArg (fun v : Fin d → ℝ => y • θ.ofLp+v) (WithLp.ofLp_smul 2 z η)
            _ = _ := rfl
          have hCoord : (y • θ+z • η).ofLp j=y*θ.ofLp j+z*η.ofLp j :=
            congrArg (fun v : Fin d → ℝ => v j) hCoords
          simp only [map_add,map_mul,hC,hY,hZ]
          rw [hθj,hηj,hCoord]
          ring
    have hc : (ev y z).comp (C₂.comp (C₁.comp MvPolynomial.C))=RingHom.id ℝ := by
      apply RingHom.ext
      intro r
      change ev y z (C₂ (C₁ (MvPolynomial.C r)))=r
      rw [hC]
      exact MvPolynomial.eval_C (f := vals θ η) r
    have hEval : ev y z (MvPolynomial.eval₂Hom (C₂.comp (C₁.comp MvPolynomial.C)) cs N) =
        MvPolynomial.eval (coord 1 θ (y • θ+z • η)) N := by
      have hMap := MvPolynomial.map_eval₂Hom (C₂.comp (C₁.comp MvPolynomial.C)) cs (ev y z) N
      rw [hc,hv] at hMap
      exact hMap
    have hNum : MvPolynomial.eval (coord 1 θ (y • θ+z • η)) N =
        inner ℝ (X (y • θ+z • η)) θ := by
      let w := y • θ+z • η
      have h := hN 1 θ w
      change MvPolynomial.eval (coord 1 θ w) N =
        inner ℝ (((1+(1:ℝ)*p w):ℝ) • w+(1:ℝ) • G w) θ at h
      rw [one_mul,one_smul] at h
      exact h
    change ev y z (MvPolynomial.eval₂Hom (C₂.comp (C₁.comp MvPolynomial.C)) cs N-
      C₂ (C₁ (1+qθ))*Y) = _
    rw [map_sub,map_mul,hEval,hC,hY,map_add,map_one,hθP,hNum]
  have hPole (ε : ℝ) (hε : |ε|=1) :
      ev ε 0 F=0 ∧ HasDerivAt (fun z : ℝ => ev ε z F) 0 0 := by
    let x := ε • θ
    have hNorm : ‖x‖ = 1 := by rw [show x = ε • θ from rfl,norm_smul,Real.norm_eq_abs,hε,hθ,mul_one]
    have hEven : p x=p θ := by
      rcases (abs_eq (show 0 ≤ (1:ℝ) from zero_le_one)).mp hε with e | e
      · simp [x,e]
      · have hx : x = -θ := by simp [x,e]
        rw [hx]
        exact he θ.ofLp
    have hε₂ : ε^2=1 := by rw [← sq_abs,hε,one_pow]
    have hε₀ : ε ≠ 0 := by
      intro h
      rw [h,abs_zero] at hε
      exact zero_ne_one hε
    have rows := manuscript_actual_polynomial_normal_tangent_rows d P 1 x hNorm
    have hVal : inner ℝ (X x) θ=(1+p θ)*ε := by
      have hh : ε*inner ℝ (X x) θ=1+p θ := by
        calc
          _ = inner ℝ x (X x) := by
            rw [show x = ε • θ from rfl,real_inner_smul_left,real_inner_comm θ]
          _ = _ := by
            have hpX : inner ℝ x (X x)=1+p x := by
              have hr : inner ℝ x (((1+(1:ℝ)*p x):ℝ) • x+(1:ℝ) • G x)=1+(1:ℝ)*p x :=
                rows.1
              rw [one_mul,one_smul] at hr
              exact hr
            exact hpX.trans (congrArg (fun u : ℝ => 1+u) hEven)
      calc
        _ = (ε*ε)*inner ℝ (X x) θ := by rw [← pow_two,hε₂,one_mul]
        _ = _ := by rw [mul_assoc,hh,mul_comm]
    have hTan : inner ℝ (fderiv ℝ X x η) θ=0 := by
      have hηx : inner ℝ x η=0 := by
        rw [show x = ε • θ from rfl,real_inner_smul_left,hη,mul_zero]
      have hh : inner ℝ x (fderiv ℝ X x η)=0 := by
        simpa only [one_mul,one_smul,X] using rows.2 η hηx
      rw [show x = ε • θ from rfl,real_inner_smul_left] at hh
      have hZero : inner ℝ θ (fderiv ℝ X x η)=0 :=
        (mul_eq_zero.mp hh).resolve_left hε₀
      exact (real_inner_comm θ (fderiv ℝ X x η)).trans hZero
    constructor
    · rw [hF,zero_smul,add_zero,hVal,sub_self]
    · let c := fun z : ℝ => x+z • η
      have hcD : HasDerivAt c η 0 := by
        have hsmul : HasDerivAt (fun z : ℝ => z • η) η (0:ℝ) := by
          have h := (hasDerivAt_id (0:ℝ)).smul_const η
          change HasDerivAt (fun z : ℝ => z • η) ((1:ℝ) • η) (0:ℝ) at h
          rw [one_smul] at h
          exact h
        change HasDerivAt (fun z : ℝ => x+z • η) η (0:ℝ)
        exact hsmul.const_add x
      have hxD : HasFDerivAt X (fderiv ℝ X x) (c 0) := by
        rw [show c 0=x by simp [c]]
        simpa only [one_mul,one_smul,X] using manuscript_actual_polynomial_normal_hasFDerivAt d P 1 x
      have hXc : HasDerivAt (fun z => X (c z)) (fderiv ℝ X x η) 0 :=
        hxD.comp_hasDerivAt 0 hcD
      have hh := ((innerSL ℝ θ).hasFDerivAt).comp_hasDerivAt 0 hXc
      have hz : (innerSL ℝ θ) (fderiv ℝ X x η)=0 := by
        change inner ℝ θ (fderiv ℝ X x η)=0
        exact (real_inner_comm _ _).trans hTan
      rw [hz] at hh
      have hEq : (fun z : ℝ => ev ε z F) =
          fun z : ℝ => (innerSL ℝ θ) (X (c z))-(1+p θ)*ε := by
        funext z
        rw [hF]
        change inner ℝ (X (c z)) θ-(1+p θ)*ε =
          inner ℝ θ (X (c z))-(1+p θ)*ε
        rw [real_inner_comm θ]
      rw [hEq]
      exact hh.sub_const _
  have hB := manuscript_joint_bivariate_pole_quotient_specialization F ρ hPole y z hz
  let w := y • θ+z • η
  have hy : inner ℝ θ w=y := by
    change inner ℝ θ (y • θ+z • η)=y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hθ,one_pow,hη,mul_one,mul_zero,add_zero]
  have hReal := hB
  change ev y z F=(1-y^2)*ev y z (manuscriptJointBivariatePoleQuotient F) at hReal
  rw [hF] at hReal
  change inner ℝ (X w) θ-(1+p θ)*y = _ at hReal
  have hw : X w=w+L w := by
    simp only [X,L,add_smul,one_smul,add_assoc]
  have hy' : inner ℝ w θ=y := (real_inner_comm θ w).trans hy
  have hLin : inner ℝ (L w) θ=inner ℝ θ (L w) := real_inner_comm θ (L w)
  rw [hw,inner_add_left,hy',hLin] at hReal
  change inner ℝ θ (L w)-p θ*y=(1-y^2)*ev y z (manuscriptJointBivariatePoleQuotient F)
  linarith only [hReal]

end TuranConvex
