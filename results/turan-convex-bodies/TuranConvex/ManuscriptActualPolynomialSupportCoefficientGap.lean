module
public import TuranConvex.ManuscriptActualPolynomialSupportBodies
public import TuranConvex.ManuscriptActualPolynomialHalfspaceBody
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set Metric
namespace TuranConvex

/-- True unit-sphere polynomial values and normal displacements. The
signed one-polynomial support theorem supplies a uniform coefficient
normal-gap bound, not only a bound for one chosen parameter. -/
public theorem manuscript_actual_polynomial_support_coefficient_gap
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ z : Fin d → ℝ, MvPolynomial.eval (fun i => -z i) P=MvPolynomial.eval z P) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let p := fun x:E=>MvPolynomial.eval x.ofLp P
    let G := compareShapeVariation_polynomialTangentGradient d P
    let Y := fun x:E=>p x • x+G x
    ∃ B C:ℝ,0≤B ∧ 0≤C ∧ (∀ θ:S,|p θ.val|≤B) ∧
      (∀ θ:S, inner ℝ (Y θ.val) θ.val=p θ.val) ∧
      ∀ θ ω:S, |p θ.val-inner ℝ (Y ω.val) θ.val|≤C*(1-inner ℝ ω.val θ.val) := by
  intro E S p G Y
  obtain ⟨B,hB,hVal,_⟩ := manuscript_actual_polynomial_halfspace_body d P he
  obtain ⟨δ,hδ,hBody⟩ := manuscript_actual_polynomial_support_bodies d P he
  let t := δ/2
  have ht : 0<t := by dsimp [t]; linarith
  have htp : |t|<δ := by rw [abs_of_pos ht]; dsimp [t]; linarith
  have htn : |-t|<δ := by rw [abs_neg]; exact htp
  let X (s:ℝ) (ω:E) := (1+s*p ω) • ω+s • G ω
  have hX (s:ℝ) (ω:E) : X s ω=ω+s • Y ω := by
    dsimp [X,Y]
    rw [smul_add,add_smul,one_smul,mul_smul]
    abel
  have hLin (s:ℝ) (θ ω:E) :
      1+s*p θ-inner ℝ (X s ω) θ =
      (1-inner ℝ ω θ)+s*(p θ-inner ℝ (Y ω) θ) := by
    rw [hX,inner_add_left,real_inner_smul_left]
    ring
  have hPos := hBody t htp
  have hNeg := hBody (-t) htn
  refine ⟨B,t⁻¹,hB,inv_nonneg.mpr ht.le,hVal,?_,?_⟩
  · intro θ
    have hn : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    have hEq := (hPos.2.2.2.2.2.2.1 θ).2.1
    change inner ℝ (X t θ.val) θ.val=1+t*p θ.val at hEq
    rw [hX,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn] at hEq
    have hmul : t*(inner ℝ (Y θ.val) θ.val-p θ.val)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ht.ne')
  · intro θ ω
    have ha := hPos.2.2.2.2.2.2.2.1 θ ω
    have hb := hNeg.2.2.2.2.2.2.2.1 θ ω
    change (1/2)*(1-inner ℝ θ.val ω.val) ≤
      1+t*p θ.val-inner ℝ (X t ω.val) θ.val at ha
    change (1/2)*(1-inner ℝ θ.val ω.val) ≤
      1+(-t)*p θ.val-inner ℝ (X (-t) ω.val) θ.val at hb
    rw [real_inner_comm ω.val θ.val,hLin] at ha hb
    have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    have hω : ‖ω.val‖=1 := mem_sphere_zero_iff_norm.mp ω.property
    have hangle : inner ℝ ω.val θ.val ≤ 1 := by
      simpa only [hω,hθ,mul_one] using
        ((le_abs_self (inner ℝ ω.val θ.val)).trans (abs_real_inner_le_norm ω.val θ.val))
    have hn : 0≤1-inner ℝ ω.val θ.val:=sub_nonneg.mpr hangle
    rw [← div_eq_inv_mul,le_div_iff₀ ht]
    calc
      |p θ.val-inner ℝ (Y ω.val) θ.val| *t =
          |(p θ.val-inner ℝ (Y ω.val) θ.val)*t| := by rw [abs_mul,abs_of_pos ht]
      _ ≤ 1-inner ℝ ω.val θ.val := abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end TuranConvex
