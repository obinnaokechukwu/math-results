module
public import TuranConvex.ActualCasimirPolynomialFiltration
public import TuranConvex.ActualCasimirGradientPairing
public import TuranConvex.ActualEvenSpanSupportedPolynomialRepresentation
public import TuranConvex.ActualSphereContinuousIntegralProductBilinear

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace TuranConvex

/-- Each actual orthogonal stratum of the sphere's even polynomial
filtration has the exact degree-2m Casimir eigenvalue. The proof uses
preservation of the preceding finite span and actual Haar symmetry:
the lower remainder is orthogonal to itself. -/
public theorem actual_orthogonal_stratum_casimir_eigen
    (d m : ℕ) (hd:0<d)
    (s : ℕ→Finset C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hmem : ∀ n,∀ v∈s n,∃ a:Fin d→ℕ,
      (∑ i,a i)≤2*n ∧ Even (∑ i,a i) ∧ v=actual_sphere_monomial_map d a)
    (hcover : ∀ n,∀ a:Fin d→ℕ,(∑ i,a i)≤2*n→Even (∑ i,a i)→
      actual_sphere_monomial_map d a∈s n)
    (hMono : Monotone (fun n=>Submodule.span ℝ (↑(s n):Set
      C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))))
    (f : C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hf : f∈Submodule.span ℝ (↑(s m):Set C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ)))
    (hOrth : let E := EuclideanSpace ℝ (Fin d)
      let S := sphere (0:E) 1
      let μ : Measure E := volume
      let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
      ∀ v∈Submodule.span ℝ (↑(s (m-1)):Set C(S,ℝ)),m≠0→
        (∫ θ:S,f θ*v θ ∂σ)=0) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let eig := (2*(m:ℝ))*(2*(m:ℝ)+(d:ℝ)-2)
    ∃ P : MvPolynomial (Fin d) ℝ,
      P.totalDegree≤2*m ∧ (∀ b∈P.support,Even (∑ i,b i)) ∧
      (∀ θ:S,f θ=MvPolynomial.eval θ.val.ofLp P) ∧
      (∀ θ:S,MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d P)=eig*f θ) ∧
      ∀ Q : MvPolynomial (Fin d) ℝ,
        (∫ θ:S,inner ℝ (compareShapeVariation_polynomialTangentGradient d P θ.val)
            (compareShapeVariation_polynomialTangentGradient d Q θ.val) ∂σ)=
          eig*(∫ θ:S,f θ*MvPolynomial.eval θ.val.ofLp Q ∂σ) := by
  classical
  intro E S μ σ eig
  let F (p:MvPolynomial (Fin d) ℝ) : C(S,ℝ) :=
    ⟨fun θ=>MvPolynomial.eval θ.val.ofLp p,
      (compareShapeVariation_euclideanPolynomial_contDiff d p).continuous.comp continuous_subtypeVal⟩
  let C := fun p:MvPolynomial (Fin d) ℝ=>F (actual_casimir_polynomial d p)
  let V := fun n=>Submodule.span ℝ (↑(s n):Set C(S,ℝ))
  obtain ⟨P,hP,hParity,hEval⟩ := actual_even_span_supported_polynomial_representation d m s hmem f hf
  have hF : F P=f := by ext θ; exact (hEval θ).symm
  obtain ⟨R,hR,hCas⟩ := actual_casimir_polynomial_filtration d m P hP hParity s hcover
  have hCP : C P=eig•f+R := by
    ext θ
    change MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d P)=eig*f θ+R θ
    rw [hCas θ,← hEval θ]
  obtain ⟨B,hB,hSym,hPos⟩ := actual_sphere_continuous_integral_product_bilinear d hd
  have hSelfAdj (p q:MvPolynomial (Fin d) ℝ) : B (C p) (F q)=B (F p) (C q) := by
    rw [hB,hB]
    change (∫ θ:S,MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d p)*
        MvPolynomial.eval θ.val.ofLp q ∂σ)=
      ∫ θ:S,MvPolynomial.eval θ.val.ofLp p*MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d q) ∂σ
    rw [actual_casimir_gradient_pairing d hd p q]
    have he : (fun θ:S=>MvPolynomial.eval θ.val.ofLp p*
        MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d q))=
      fun θ:S=>MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d q)*
        MvPolynomial.eval θ.val.ofLp p := funext (fun θ=>mul_comm _ _)
    rw [he,actual_casimir_gradient_pairing d hd q p]
    exact integral_congr_ae (ae_of_all _ (fun θ=>real_inner_comm _ _))
  have hR0 : R=0 := by
    by_cases hm:m=0
    · simpa only [ite_eq_left hm] using hR
    · have hRV : R∈V (m-1) := by simpa only [ite_eq_right hm] using hR
      obtain ⟨Q,hQ,hQParity,hQeval⟩ :=
        actual_even_span_supported_polynomial_representation d (m-1) s hmem R hRV
      have hFQ : F Q=R := by ext θ; exact (hQeval θ).symm
      obtain ⟨U,hU,hCQ⟩ := actual_casimir_polynomial_filtration d (m-1) Q hQ hQParity s hcover
      let e := (2*((m-1:ℕ):ℝ))*(2*((m-1:ℕ):ℝ)+(d:ℝ)-2)
      have hCq : C Q=e•R+U := by
        ext θ
        change MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d Q)=e*R θ+U θ
        rw [hCQ θ,← hQeval θ]
      have hUV : U∈V (m-1) := by
        by_cases hm':m-1=0
        · have h0 : U=0 := by simpa only [ite_eq_left hm'] using hU
          rw [h0]
          exact (V (m-1)).zero_mem
        · have hmemU : U∈V (m-1-1) := by simpa only [ite_eq_right hm'] using hU
          exact hMono (Nat.sub_le _ _) hmemU
      have hCQmem : C Q∈V (m-1) := by
        rw [hCq]
        exact (V (m-1)).add_mem ((V (m-1)).smul_mem e hRV) hUV
      have hBR : B f R=0 := by rw [hB]; exact hOrth R hRV hm
      have hBCQ : B f (C Q)=0 := by rw [hB]; exact hOrth (C Q) hCQmem hm
      have hp := hSelfAdj P Q
      rw [hF,hFQ,hCP,hBCQ,map_add,map_smul] at hp
      change eig*B f R+B R R=0 at hp
      rw [hBR,mul_zero,zero_add] at hp
      by_contra hne
      exact (ne_of_gt (hPos R hne)) hp
  have hEigen (θ:S) : MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d P)=eig*f θ := by
    have hh := congrArg (fun v:C(S,ℝ)=>v θ) hCP
    change MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d P)=eig*f θ+R θ at hh
    rw [hR0] at hh
    simpa only [zero_apply,add_zero] using hh
  refine ⟨P,hP,hParity,hEval,hEigen,?_⟩
  intro Q
  rw [← actual_casimir_gradient_pairing d hd P Q,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun θ=>by
    change MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d P)*MvPolynomial.eval θ.val.ofLp Q=
      eig*(f θ*MvPolynomial.eval θ.val.ofLp Q)
    rw [hEigen θ,mul_assoc])

end TuranConvex
