module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.FiniteMonomialExponentTransfer
public import TuranConvex.FinitePathMonomialHasDerivAt
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open scoped BigOperators
namespace TuranConvex

/-- Literal rotational derivative of an ambient monomial, using the true
projected polynomial gradient. A coordinate transfer formula proves the
degree preservation, including zeros without division. -/
public theorem actual_polynomial_monomial_rotation_formula
    (d : ℕ) (a : Fin d→ℕ) (i j : Fin d) (hij : i≠j)
    (x : EuclideanSpace ℝ (Fin d)) :
    let _E := EuclideanSpace ℝ (Fin d)
    let α : Fin d→₀ ℕ := Finsupp.equivFunOnFinite.symm a
    let P : MvPolynomial (Fin d) ℝ := MvPolynomial.monomial α 1
    let G := compareShapeVariation_polynomialTangentGradient d P x
    let u := Function.update a i (a i-1)
    let v := Function.update a j (a j-1)
    let b := Function.update u j (u j+1)
    let c := Function.update v i (v i+1)
    x j*G i-x i*G j =
      (a i:ℝ)*(∏ k:Fin d,(x k)^(b k)) -
      (a j:ℝ)*(∏ k:Fin d,(x k)^(c k)) := by
  classical
  intro E α P G u v b c
  let V₀ := fun k:Fin d=>if k=i then x j else if k=j then -x i else 0
  let V : E := WithLp.toLp 2 V₀
  let γ : ℝ→E := fun t=>x+t•V
  let f (k:Fin d) (t:ℝ) := x k+t*V₀ k
  let A : ℝ→ℝ := fun t=>∏ k:Fin d,(f k t)^(a k)
  have hf (k:Fin d) : HasDerivAt (f k) (V₀ k) 0 := by
    change HasDerivAt (fun t:ℝ=>x k+t*V₀ k) (V₀ k) 0
    simpa only [one_mul,id_eq] using ((hasDerivAt_id (0:ℝ)).mul_const (V₀ k)).const_add (x k)
  let T := fun k:Fin d=>
    (∏ l∈Finset.univ.erase k,(x l)^(a l))*((a k:ℝ)*(x k)^(a k-1)*V₀ k)
  have hA : HasDerivAt A (∑ k:Fin d,T k) 0 := by
    have hh := finite_path_monomial_hasDerivAt d a f V₀ 0 hf
    simpa only [f,zero_mul,add_zero,A,T] using hh
  have hAeval (t:ℝ) : A t=MvPolynomial.eval (γ t).ofLp P := by
    change (∏ k:Fin d,(f k t)^(a k))=MvPolynomial.eval (γ t).ofLp (MvPolynomial.monomial α 1)
    rw [MvPolynomial.eval_monomial,one_mul,Finsupp.prod_fintype]
    · apply Finset.prod_congr rfl
      intro k _
      rfl
    · intro k
      exact pow_zero _
  have hγ : HasDerivAt γ V 0 := by
    have hh := ((hasDerivAt_id (0:ℝ)).smul_const V).const_add x
    change HasDerivAt (fun t:ℝ=>x+t•V) V 0
    simpa only [one_smul,id_eq] using hh
  have hγ0 : γ 0=x := by simp [γ]
  have hWedge := compareShapeVariation_polynomialOrbit_derivativeWedge d i j hij P γ x hγ0 A
    (∑ k:Fin d,T k) hAeval hA (by
      convert hγ using 1
      apply PiLp.ext
      intro k
      change _ = V₀ k
      dsimp only [V₀]
      norm_num)
  have hTwo : (∑ k:Fin d,T k)=T i+T j := by
    let t : Finset (Fin d) := {i,j}
    have hsub : t⊆(Finset.univ : Finset (Fin d)) := Finset.subset_univ _
    calc
      _ = ∑ k∈t,T k := by
        symm
        apply Finset.sum_subset hsub
        intro k _ hk
        have hki : k≠i := fun he=>hk (by simp [t,he])
        have hkj : k≠j := fun he=>hk (by simp [t,he])
        dsimp only [T,V₀]
        rw [ite_eq_right hki,ite_eq_right hkj,mul_zero,mul_zero]
      _ = _ := by rw [show t={i,j} from rfl,Finset.sum_pair hij]
  have hTi : T i=(a i:ℝ)*(∏ k:Fin d,(x k)^(b k)) := by
    by_cases hai:a i=0
    · simp [T,hai]
    · have hh := (finite_monomial_exponent_transfer d a (fun k=>x k) i j hij (Nat.pos_of_ne_zero hai)).2
      change (∏ k∈Finset.univ.erase i,(x k)^(a k))*(x i)^(a i-1)*x j=∏ k,(x k)^(b k) at hh
      calc
        _ = (a i:ℝ)*((∏ k∈Finset.univ.erase i,(x k)^(a k))*(x i)^(a i-1)*x j) := by
          dsimp only [T,V₀]
          rw [ite_eq_left rfl]
          ring
        _ = _ := by rw [hh]
  have hTj : T j=-(a j:ℝ)*(∏ k:Fin d,(x k)^(c k)) := by
    by_cases haj:a j=0
    · simp [T,haj]
    · have hh := (finite_monomial_exponent_transfer d a (fun k=>x k) j i hij.symm (Nat.pos_of_ne_zero haj)).2
      change (∏ k∈Finset.univ.erase j,(x k)^(a k))*(x j)^(a j-1)*x i=∏ k,(x k)^(c k) at hh
      calc
        _ = -(a j:ℝ)*((∏ k∈Finset.univ.erase j,(x k)^(a k))*(x j)^(a j-1)*x i) := by
          dsimp only [T,V₀]
          rw [ite_eq_right hij.symm,ite_eq_left rfl]
          ring
        _ = _ := by rw [hh]
  change (∑ k:Fin d,T k)=x j*G i-x i*G j at hWedge
  rw [←hWedge,hTwo,hTi,hTj]
  ring

end TuranConvex
