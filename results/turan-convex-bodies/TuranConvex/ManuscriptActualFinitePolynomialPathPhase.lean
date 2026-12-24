module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptActualPolynomialPhasePoleCancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

/-- Literal phase for the original finite polynomial support path. In this
formula each coefficient is the corresponding true normal-field defect;
each vanishes to second order in the transverse radius independently of
the deformation parameter. The same finite family works at both poles. -/
public theorem manuscript_actual_finite_polynomial_path_phase
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ)
    (he : ∀ j z, MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient d (P j)
    let Xj := fun j (w : E) => (p j w) • w + G j w
    let h := fun (s : ℝ) (w : E) => 1 + ∑ j : Fin m, s^(j.val+1)*p j w
    let X := fun (s : ℝ) (w : E) => w + ∑ j : Fin m, s^(j.val+1) • Xj j w
    let A := fun j (θ w : E) => inner ℝ θ (Xj j w) - (p j θ)*inner ℝ θ w
    (∀ s θ w, h s θ ≠ 0 →
        inner ℝ θ (X s w)/h s θ =
          inner ℝ θ w+(∑ j : Fin m, s^(j.val+1)*A j θ w)/h s θ) ∧
    ∃ C : Fin m → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ j θ w, ‖θ‖ = 1 → ‖w‖ = 1 → |A j θ w| ≤ C j*(1 - |inner ℝ θ w|) := by
  classical
  intro E p G Xj h X A
  have hBase (j : Fin m) (s : ℝ) (θ w : E) :
      inner ℝ θ (((1+s*p j w):ℝ) • w+s • G j w) =
        (1+s*p j θ)*inner ℝ θ w+s*A j θ w := by
    simp only [A,Xj,inner_add_right,real_inner_smul_right]
    ring
  constructor
  · intro s θ w hh
    have hX : inner ℝ θ (X s w) =
          inner ℝ θ w + ∑ j : Fin m, s^(j.val+1)*inner ℝ θ (Xj j w) := by
      simp only [X,inner_add_right,inner_sum,real_inner_smul_right]
    rw [hX]
    apply (div_eq_iff hh).2
    have hg : (∑ j : Fin m, s^(j.val+1)*A j θ w) / h s θ * h s θ =
        ∑ j : Fin m, s^(j.val+1)*A j θ w := div_mul_cancel₀ _ hh
    rw [add_mul,hg]
    have hS : (∑ j : Fin m, s^(j.val+1)*(p j θ*inner ℝ θ w)) =
        (∑ j : Fin m, s^(j.val+1)*p j θ)*inner ℝ θ w := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)
    simp only [A,h,mul_sub,Finset.sum_sub_distrib,hS]
    ring
  · have hCancel (j : Fin m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ w : E, ‖θ‖ = 1 → ‖w‖ = 1 →
      |A j θ w| ≤ C*(1 - |inner ℝ θ w|) := by
      obtain ⟨hPhase,C,hC,hBound⟩ := manuscript_actual_polynomial_phase_pole_cancellation d (P j) (he j)
      refine ⟨C,hC,?_⟩
      intro θ w hθ hw
      let s : ℝ := if p j θ = -1 then 2 else 1
      have hs : s ≠ 0 := by dsimp only [s]; split <;> norm_num
      have hh : 1+s*p j θ ≠ 0 := by
        dsimp only [s]
        split
        · rename_i hj
          rw [hj]
          norm_num
        · rename_i hj
          intro hv
          apply hj
          linarith only [hv]
      have hSp : inner ℝ θ (((1+s*p j w):ℝ) • w+s • G j w) / (1+s*p j θ) =
          inner ℝ θ w+(s/(1+s*p j θ))*(inner ℝ θ w*(p j w-p j θ)+
            (fderiv ℝ (p j) w) (θ-(inner ℝ θ w) • w)) := hPhase s θ w hh
      let a := inner ℝ θ w*(p j w-p j θ)+(fderiv ℝ (p j) w) (θ-(inner ℝ θ w) • w)
      change _ = inner ℝ θ w+(s/(1+s*p j θ))*a at hSp
      rw [hBase j s θ w] at hSp
      have hv := (div_eq_iff hh).1 hSp
      have hD : s/(1+s*p j θ)*(1+s*p j θ)=s := div_mul_cancel₀ _ hh
      have hRight : (inner ℝ θ w + (s/(1+s*p j θ))*a)*(1+s*p j θ) =
          (1+s*p j θ)*inner ℝ θ w+s*a := by
        calc
          _ = (1+s*p j θ)*inner ℝ θ w+(s/(1+s*p j θ)*(1+s*p j θ))*a := by ring
          _ = _ := by rw [hD]
      rw [hRight] at hv
      have hl : s*A j θ w=s*a := by linarith only [hv]
      have heq := mul_left_cancel₀ hs hl
      rw [heq]
      exact hBound θ w hθ hw
    choose C hC hA using hCancel
    exact ⟨C,hC,hA⟩

end TuranConvex
