module

public import TuranConvex.ManuscriptTayAngularParityProjection
public import TuranConvex.ManuscriptActualEvenSupportLatitudePolynomial
public import TuranConvex.ManuscriptActualLatitudeChartPoint
public import TuranConvex.ManuscriptActualTransverseSphereAntipodal
public import TuranConvex.ManuscriptTayOddLatitudeFromEvenProduct
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Metric MeasureTheory Polynomial
open scoped BigOperators

namespace TuranConvex

/-- The actual transverse spherical average is one literal
univariate polynomial, including the odd angular case.
Its degree bound and parity hold globally as a polynomial;
its physical values use the actual Haar-to-sphere fibre. -/
public theorem manuscript_tay_actual_transverse_parity_average
    (D q : ℕ) (Q : MvPolynomial (Fin D) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) (hθ : ‖θ‖=1)
    (hQ : ∀ w : EuclideanSpace ℝ (Fin D), ‖w‖=1 →
      MvPolynomial.eval (-w).ofLp Q=(-1:ℝ)^(q+1)*MvPolynomial.eval w.ofLp Q) :
    let E := EuclideanSpace ℝ (Fin D)
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let ν := (volume : Measure W).toSphere
    let u := fun y (ω : S) => y • θ+Real.sqrt (1-y^2) • (ω.val:E)
    ∃ T : Polynomial ℝ, T.natDegree≤2*(Q.totalDegree+1)+1 ∧
      (∀ y : ℝ, 0≤1-y^2 → T.eval y =
        ∫ ω : S,MvPolynomial.eval (u y ω).ofLp Q ∂ν) ∧
      (∀ y : ℝ, T.eval (-y)=(-1:ℝ)^(q+1)*T.eval y) ∧
      ((-1:ℝ)^(q+1)= -1 → ∃ B : Polynomial ℝ,
        B.natDegree≤Q.totalDegree+1 ∧ T=Polynomial.X*B.comp (Polynomial.X^2)) := by
  intro E W S ν u
  classical
  let ε := (-1:ℝ)^(q+1)
  have hε : ε^2=1 := by
    dsimp [ε]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  let R := manuscriptTayAngularParity ε Q
  have hRdeg : R.totalDegree≤Q.totalDegree :=
    manuscript_tay_angular_parity_degree ε Q
  have hRneg (x : Fin D→ℝ) : MvPolynomial.eval (fun i => -x i) R=ε*MvPolynomial.eval x R :=
    manuscript_tay_angular_parity_exact ε hε Q x
  have hU (y : ℝ) (hy : 0≤1-y^2) (ω : S) : ‖u y ω‖=1 := by
    have hv : ‖(ω.val:E)‖=1 := mem_sphere_zero_iff_norm.mp ω.property
    have hp : inner ℝ θ (ω.val:E)=0 := ω.val.property
    have hp' : inner ℝ (y • θ) (Real.sqrt (1-y^2) • (ω.val:E))=0 := by
      rw [real_inner_smul_left,real_inner_smul_right,hp,mul_zero,mul_zero]
    have hP : ‖u y ω‖^2=‖y • θ‖^2+‖Real.sqrt (1-y^2) • (ω.val:E)‖^2 := by
      simpa only [u,pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hp'
    rw [norm_smul,norm_smul,hθ,hv,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,Real.sq_sqrt hy] at hP
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith only [hP])
  have hSame (y : ℝ) (hy : 0≤1-y^2) (ω : S) :
      MvPolynomial.eval (u y ω).ofLp R=MvPolynomial.eval (u y ω).ofLp Q :=
    manuscript_tay_angular_parity_same ε hε Q (u y ω).ofLp
      (by
        change MvPolynomial.eval (-(u y ω).ofLp) Q = ε*MvPolynomial.eval (u y ω).ofLp Q
        have hq := hQ (u y ω) (hU y hy ω)
        rw [WithLp.ofLp_neg] at hq
        exact hq)
  let F := fun y (ω : S) => MvPolynomial.eval (u y ω).ofLp R
  let J := fun y => ∫ ω : S,F y ω ∂ν
  have hCont (y : ℝ) : Continuous (F y) := by
    have hInc : Continuous (fun ω : S => (ω.val:E)) :=
      (continuous_subtypeVal : Continuous (fun x : W => (x:E))).comp continuous_subtypeVal
    have hU' : Continuous (u y) := by
      change Continuous (fun ω : S => y • θ+Real.sqrt (1-y^2) • (ω.val:E))
      exact (continuous_const : Continuous (fun _ : S => y • θ)).add
        ((continuous_const : Continuous (fun _ : S => Real.sqrt (1-y^2))).smul hInc)
    have hPoly (P : MvPolynomial (Fin D) ℝ) : Continuous (fun x : E => MvPolynomial.eval x.ofLp P) := by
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
    exact (hPoly R).comp hU'
  have hJ (y : ℝ) (hy : 0≤1-y^2) : J y =
      ∫ ω : S,MvPolynomial.eval (u y ω).ofLp Q ∂ν := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (hSame y hy)
  rcases (show ε=1 ∨ ε= -1 by
    have hfac : (ε-1)*(ε+1)=0 := by nlinarith only [hε]
    rcases mul_eq_zero.mp hfac with h₁|h₂
    · exact Or.inl (by linarith only [h₁])
    · exact Or.inr (by linarith only [h₂])) with hEven | hOdd
  · have hGlob (x : Fin D→ℝ) : MvPolynomial.eval (fun i => -x i) R=MvPolynomial.eval x R := by
      rw [hRneg,hEven,one_mul]
    obtain ⟨B,hB,hEval,_⟩ := manuscript_actual_even_support_latitude_polynomial D R hGlob θ
    let T := B.comp (Polynomial.X^2)
    have hDeg : T.natDegree≤2*(Q.totalDegree+1)+1 := by
      apply Polynomial.natDegree_comp_le.trans
      rw [Polynomial.natDegree_X_pow]
      omega
    refine ⟨T,hDeg,fun y hy => ?_,fun y => ?_,?_⟩
    · rw [show T.eval y=B.eval (y^2) by simp [T,Polynomial.eval_comp],hEval y hy]
      exact hJ y hy
    · change T.eval (-y)=ε*T.eval y
      rw [hEven,one_mul]
      simp [T,Polynomial.eval_comp]
    · intro hBad
      have hFalse : (1:ℝ)= -1 := hEven.symm.trans hBad
      norm_num at hFalse
  · let L : MvPolynomial (Fin D) ℝ :=
      ∑ i : Fin D,MvPolynomial.C (θ.ofLp i)*MvPolynomial.X i
    have hL (x : E) : MvPolynomial.eval x.ofLp L=inner ℝ θ x := by
      simp [L,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have hLglob (x : Fin D→ℝ) : MvPolynomial.eval (fun i => -x i) L =
        -MvPolynomial.eval x L := by
      simp [L,Finset.sum_neg_distrib,mul_neg]
    have hLdeg : L.totalDegree≤1 := by
      apply MvPolynomial.totalDegree_finsetSum_le
      intro i _
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    let P := L*R
    have hPglob (x : Fin D→ℝ) : MvPolynomial.eval (fun i => -x i) P =
        MvPolynomial.eval x P := by
      rw [map_mul,map_mul,hLglob,hRneg,hOdd]
      ring
    have hPdeg : P.totalDegree≤Q.totalDegree+1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    obtain ⟨B,hB,hEval,_⟩ := manuscript_actual_even_support_latitude_polynomial D P hPglob θ
    have hAx (y : ℝ) (ω : S) : inner ℝ θ (u y ω)=y := by
      have hp : inner ℝ θ (ω.val:E)=0 := ω.val.property
      rw [show u y ω=y • θ+Real.sqrt (1-y^2) • (ω.val:E) from rfl,
        inner_add_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hθ,one_pow,hp,mul_one,mul_zero,add_zero]
    have hProd (y : ℝ) (hy : 0≤1-y^2) : B.eval (y^2)=y*J y := by
      rw [hEval y hy,← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro ω
      change MvPolynomial.eval (u y ω).ofLp (L*R)=y*F y ω
      rw [map_mul,hL,hAx]
    let N := fun ω : S => (⟨-(ω:W),by
      rw [mem_sphere_zero_iff_norm,norm_neg]
      exact mem_sphere_zero_iff_norm.mp ω.property⟩ : S)
    have hN : MeasurePreserving N ν ν := manuscript_actual_transverse_sphere_antipodal (E:=W)
    have hFlip (ω : S) : F 0 (N ω)= -F 0 ω := by
      have hh : u 0 (N ω)= -u 0 ω := by simp [u,N]
      change MvPolynomial.eval (u 0 (N ω)).ofLp R=_
      rw [hh]
      change MvPolynomial.eval (-(u 0 ω).ofLp) R = -F 0 ω
      have h := hRneg (u 0 ω).ofLp
      rw [hOdd,neg_one_mul] at h
      exact h
    have hg : AEStronglyMeasurable (F 0) (Measure.map N ν) := by
      rw [hN.map_eq]
      exact (hCont 0).measurable.aestronglyMeasurable
    have hEq : (∫ ω,F 0 (N ω) ∂ν)=J 0 := by
      rw [← integral_map hN.measurable.aemeasurable hg,hN.map_eq]
    have hNeg : (∫ ω,F 0 (N ω) ∂ν)= -J 0 := by
      calc
        (∫ ω : S,F 0 (N ω) ∂ν) = ∫ ω : S,-F 0 ω ∂ν :=
          integral_congr_ae (ae_of_all _ hFlip)
        _ = -J 0 := by
          dsimp only [J]
          exact integral_neg (F 0)
    have hZero : J 0=0 := by linarith only [hEq,hNeg]
    obtain ⟨B',hB',_,hEval'⟩ := manuscript_tay_odd_latitude_from_even_product
      (Θ:=Unit) (fun _ => J) (fun _ => B) (Q.totalDegree+1)
      (fun _ => by omega) (fun _ => continuous_const) (fun _ => hZero) (fun _ => hProd)
    let T := Polynomial.X*(B' ()).comp (Polynomial.X^2)
    have hDeg : T.natDegree≤2*(Q.totalDegree+1)+1 := by
      apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_X]
      have hb := Polynomial.natDegree_comp_le (p:=B' ()) (q:=Polynomial.X^2)
      rw [Polynomial.natDegree_X_pow] at hb
      have hB'' := hB' ()
      omega
    refine ⟨T,hDeg,fun y hy => ?_,fun y => ?_,?_⟩
    · rw [show T.eval y=y*(B' ()).eval (y^2) by simp [T,Polynomial.eval_comp],
        ← hEval' () y hy]
      exact hJ y hy
    · change T.eval (-y)=ε*T.eval y
      rw [hOdd]
      simp [T,Polynomial.eval_comp]
    · intro _
      exact ⟨B' (),hB' (),rfl⟩

end TuranConvex
