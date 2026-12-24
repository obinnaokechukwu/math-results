module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ManuscriptActualPolynomialAmbientQuadraticRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- Exact normalized boundary phase for the original polynomial support path.
The part multiplied by s vanishes quadratically at both poles: the bound
is in 1−|<θ,ω>|, with a constant independent of θ and ω. -/
public theorem manuscript_actual_polynomial_phase_pole_cancellation
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ z : Fin d → ℝ, MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let D := fderiv ℝ p
    let G := compareShapeVariation_polynomialTangentGradient d P
    let h := fun (s : ℝ) (θ : E) => 1+s*p θ
    let X := fun (s : ℝ) (ω : E) => (h s ω) • ω+s • G ω
    let A := fun (θ ω : E) => let y := inner ℝ θ ω
      y*(p ω-p θ)+D ω (θ-y • ω)
    (∀ s : ℝ, ∀ θ ω : E, h s θ ≠ 0 →
       inner ℝ θ (X s ω) / h s θ = inner ℝ θ ω+(s/h s θ)*A θ ω) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ω : E, ‖θ‖ = 1 → ‖ω‖ = 1 →
      |A θ ω| ≤ C*(1-|inner ℝ θ ω|) := by
  intro E p D G h X A
  have hEven (θ : E) : p (-θ) = p θ := by
    change MvPolynomial.eval (fun i => -θ.ofLp i) P = MvPolynomial.eval θ.ofLp P
    exact he θ.ofLp
  have hGradient (θ ω : E) :
      inner ℝ θ (G ω) = D ω (θ-(inner ℝ θ ω) • ω) := by
    let g : E := WithLp.toLp 2 (fun k => D ω (EuclideanSpace.single k 1))
    have hg (v : E) : inner ℝ g v = D ω v := by
      calc
        inner ℝ g v = ∑ k : Fin d, D ω (EuclideanSpace.single k 1)*v k := by
          rw [PiLp.inner_apply]
          simp only [Real.inner_apply,g]
        _ = D ω (∑ k : Fin d, v k • EuclideanSpace.single k 1) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [map_smul,smul_eq_mul,mul_comm]
        _ = D ω v := by
          have hb : (∑ k : Fin d, v k • EuclideanSpace.single k 1) = v := by
            simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
              (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
          rw [hb]
    change inner ℝ θ (g-(inner ℝ g ω) • ω) = _
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm g θ,hg θ,hg ω,
      map_sub,map_smul,smul_eq_mul]
    ring
  constructor
  · intro s θ ω hh
    change inner ℝ θ ((h s ω) • ω+s • G ω) / h s θ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hGradient θ ω]
    change ((1+s*p ω)*inner ℝ θ ω+s*D ω (θ-(inner ℝ θ ω) • ω))/(1+s*p θ) =
      inner ℝ θ ω+(s/(1+s*p θ))*
        (inner ℝ θ ω*(p ω-p θ)+D ω (θ-(inner ℝ θ ω) • ω))
    have hh' : 1+s*p θ ≠ 0 := hh
    field_simp [hh']
    ring
  · obtain ⟨L,N,hL,hN,hDN,hTaylor⟩ :=
      manuscript_actual_polynomial_ambient_quadratic_remainder d P
    let C := 2*L+N
    have hC : 0 ≤ C := add_nonneg (mul_nonneg zero_le_two hL) hN
    refine ⟨C,hC,?_⟩
    have hOne (θ ω : E) (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) :
        |A θ ω| ≤ C*(1-inner ℝ θ ω) := by
      let y := inner ℝ θ ω
      have hyAbs : |y| ≤ 1 := by
        simpa only [hθ,hω,mul_one] using abs_real_inner_le_norm θ ω
      have hy : y ≤ 1 := (le_abs_self y).trans hyAbs
      have hy0 : 0 ≤ 1-y := sub_nonneg.mpr hy
      have hmetric : ‖θ-ω‖^2 = 2*(1-y) := by
        rw [norm_sub_sq_real,hθ,hω]
        change (1:ℝ)^2-2*y+1^2 = _
        ring
      have hT : |p θ-p ω-(D ω) (θ-ω)| ≤ L*(2*(1-y)) := by
        have hi : |p θ-p ω-(D ω) (θ-ω)| ≤ L*‖θ-ω‖^2 :=
          hTaylor ω θ hω.le hθ.le
        rwa [hmetric] at hi
      have hDθ : |D ω θ| ≤ N := by
        have hd₁ : ‖D ω θ‖ ≤ ‖D ω‖*‖θ‖ := (D ω).le_opNorm θ
        rw [Real.norm_eq_abs,hθ,mul_one] at hd₁
        exact hd₁.trans (hDN ω hω.le)
      have hEq : A θ ω = -y*(p θ-p ω-D ω (θ-ω))+(1-y)*D ω θ := by
        change y*(p ω-p θ)+D ω (θ-y • ω) = _
        simp only [map_sub,map_smul,smul_eq_mul]
        ring
      calc
        _ = |-y*(p θ-p ω-D ω (θ-ω))+(1-y)*D ω θ| := by rw [hEq]
        _ ≤ |-y*(p θ-p ω-D ω (θ-ω))|+|(1-y)*D ω θ| := abs_add_le _ _
        _ ≤ 1*(L*(2*(1-y)))+(1-y)*N := by
          rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hy0]
          exact add_le_add (mul_le_mul hyAbs hT (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hDθ hy0)
        _ = C*(1-y) := by dsimp [C]; ring
    intro θ ω hθ hω
    by_cases hy : 0 ≤ inner ℝ θ ω
    · rw [abs_of_nonneg hy]
      exact hOne θ ω hθ hω
    · have hFlip : A (-θ) ω = -A θ ω := by
        change inner ℝ (-θ) ω*(p ω-p (-θ))+
          D ω (-θ-(inner ℝ (-θ) ω) • ω) = -(inner ℝ θ ω*(p ω-p θ)+
          D ω (θ-(inner ℝ θ ω) • ω))
        rw [hEven θ,inner_neg_left]
        simp only [map_sub,map_neg,map_smul,smul_eq_mul]
        ring
      have hh := hOne (-θ) ω (by simpa only [norm_neg] using hθ) hω
      rw [hFlip,abs_neg,inner_neg_left] at hh
      rwa [abs_of_neg (lt_of_not_ge hy)]

end TuranConvex
