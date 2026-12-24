module
public import TuranConvex.ActualSphereContinuousIntegralProductBilinear
public import TuranConvex.FiniteEvenMonomialGeneratorFiltration
public import TuranConvex.NestedFiniteSpanBilinearStrata
public import TuranConvex.ActualDirectionalEvenKernelMemSpan

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace TuranConvex

/-- Actual orthogonal polynomial projection filtration on the original
normalized Haar sphere. The reference polynomial and every directional
kernel inhabit their exact finite degree spans; true projection tails
are orthogonal to all kernel sections of lower degree. -/
public theorem actual_even_polynomial_projection_filtration
    (d : ℕ) (hd : 0<d) (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ z:Fin d→ℝ,MvPolynomial.eval (fun i=>-z i) P=MvPolynomial.eval z P) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    ∃ (r:ℕ) (s:ℕ→Finset C(S,ℝ)) (f:C(S,ℝ)) (y p:ℕ→C(S,ℝ)),
      (∀ n, ∀ v∈s n, ∃ a:Fin d→ℕ,
        (∑ i,a i)≤2*n ∧ Even (∑ i,a i) ∧ v=actual_sphere_monomial_map d a) ∧
      (∀ n,∀ a:Fin d→ℕ,(∑ i,a i)≤2*n→Even (∑ i,a i)→actual_sphere_monomial_map d a∈s n) ∧
      Monotone (fun n=>Submodule.span ℝ (↑(s n):Set C(S,ℝ))) ∧
      (∀ θ:S,f θ=MvPolynomial.eval θ.val.ofLp P) ∧
      (∀ n, y n∈Submodule.span ℝ (↑(s n):Set C(S,ℝ))) ∧
      (∀ n,∀ v∈Submodule.span ℝ (↑(s n):Set C(S,ℝ)),
        (∫ θ:S,(f θ-y n θ)*v θ ∂σ)=0) ∧
      y r=f ∧
      (∀ n,(∑ i∈Finset.range (n+1),p i)=y n) ∧
      (∀ n,p n∈Submodule.span ℝ (↑(s n):Set C(S,ℝ))) ∧
      (∀ n,∀ v∈Submodule.span ℝ (↑(s n):Set C(S,ℝ)),
        (∫ θ:S,p (n+1) θ*v θ ∂σ)=0) ∧
      (∀ i j,i<j→(∫ θ:S,p j θ*p i θ ∂σ)=0) ∧
      (∀ j k, k≤j → ∀ ω:S,
        (∫ θ:S,(f θ-y j θ)*(inner ℝ (θ:E) (ω:E))^(2*k) ∂σ)=0) := by
  intro E S μ σ
  obtain ⟨B,hB,_hSym,hPos⟩ := actual_sphere_continuous_integral_product_bilinear d hd
  obtain ⟨s,hmem,hcover,hMono⟩ := finite_even_monomial_generator_filtration
    (K:=ℝ) d (actual_sphere_monomial_map d)
  let r := P.totalDegree
  have hDegree : P.totalDegree≤2*r := by dsimp only [r]; rw [two_mul]; exact Nat.le_add_right _ _
  obtain ⟨f,hf,hEval⟩ := actual_even_polynomial_bounded_span d r P hDegree he s hcover
  have hAniso : ∀ u:C(S,ℝ),u≠0→B u u≠0 := fun u hu=>(hPos u hu).ne'
  obtain ⟨y,p,hy,hYOrth,hyR,hSum,hp,hPOrth,hPair,_⟩ :=
    nested_finite_span_bilinear_strata B hAniso s hMono r f hf
  have hTail (j:ℕ) (v:C(S,ℝ)) (hv:v∈Submodule.span ℝ (↑(s j):Set C(S,ℝ))) :
      (∫ θ:S,(f θ-y j θ)*v θ ∂σ)=0 := by
    have hh := hYOrth j v hv
    rw [hB] at hh
    exact hh
  refine ⟨r,s,f,y,p,hmem,hcover,hMono,hEval,hy,hTail,hyR,hSum,hp,?_,?_,?_⟩
  · intro n v hv
    have hh := hPOrth n v hv
    rw [hB] at hh
    exact hh
  · intro i j hij
    have hh := hPair i j hij
    rw [hB] at hh
    exact hh
  · intro j k hkj ω
    obtain ⟨w,hw,hW⟩ := actual_directional_even_kernel_mem_span d k ω s hcover
    have hWj := hMono hkj hw
    have hh := hTail j w hWj
    have heq : (fun θ:S=>(f θ-y j θ)*w θ) =
        fun θ:S=>(f θ-y j θ)*(inner ℝ (θ:E) (ω:E))^(2*k) := by
      funext θ
      rw [hW θ]
    rw [heq] at hh
    exact hh

end TuranConvex
