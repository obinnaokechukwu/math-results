module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptActualPolynomialPhasePoleCancellation
import TuranConvex.ManuscriptActualPolynomialHalfspaceBody
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Metric

namespace TuranConvex

/-- The actual half-space intersection for the original even polynomial
support path is a compact origin-symmetric full-dimensional convex body.
Its support is exactly 1+s p, attained by the manuscript's normal map.
The positive support-gap inequality also makes this normal map injective. -/
public theorem manuscript_actual_polynomial_support_bodies
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ z : Fin d → ℝ, MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let G := compareShapeVariation_polynomialTangentGradient d P
    let h := fun (s : ℝ) (θ : E) => 1+s*p θ
    let X := fun (s : ℝ) (ω : E) => (h s ω) • ω+s • G ω
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val ≤ h s θ.val}
    ∃ δ > 0, ∀ s : ℝ, |s| < δ →
      IsCompact (K s) ∧ Convex ℝ (K s) ∧ (∀ x ∈ K s, -x ∈ K s) ∧
      (interior (K s)).Nonempty ∧
      closedBall (0:E) (1/2) ⊆ K s ∧ K s ⊆ closedBall 0 2 ∧
      (∀ θ : S, X s θ.val ∈ K s ∧
        inner ℝ (X s θ.val) θ.val = h s θ.val ∧
        sSup ((fun x : E => inner ℝ x θ.val) '' K s) = h s θ.val) ∧
      (∀ θ ω : S, (1/2)*(1-inner ℝ θ.val ω.val) ≤
        h s θ.val-inner ℝ (X s ω.val) θ.val) ∧
      Function.Injective (fun θ : S => X s θ.val) := by
  intro E S p G h X K
  obtain ⟨hPhase,C,hC,hA⟩ := manuscript_actual_polynomial_phase_pole_cancellation d P he
  obtain ⟨B,hB,hV,hDomain⟩ := manuscript_actual_polynomial_halfspace_body d P he
  let A (θ ω : E) := inner ℝ θ ω*(p ω-p θ)+
    (fderiv ℝ p ω) (θ-(inner ℝ θ ω) • ω)
  have hn (θ : S) : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hDpos : 0 < B+C+1 := add_pos_of_nonneg_of_pos (add_nonneg hB hC) zero_lt_one
  let δ := (1/2)/(B+C+1)
  refine ⟨δ,div_pos (by norm_num) hDpos,?_⟩
  intro s hs
  have hSmall : |s| * (B+C) ≤ 1/2 := by
    have hQ : |s| * (B+C+1) < 1/2 := (lt_div_iff₀ hDpos).1 hs
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg s)).trans hQ.le
  have hSmallB : |s| * B ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hC) (abs_nonneg s)).trans hSmall
  obtain ⟨hH,hCompact,hConvex,hSym,hInt,hLow,hTop⟩ := hDomain s hSmallB
  have hEq (θ ω : S) :
      h s θ.val-inner ℝ (X s ω.val) θ.val =
        h s θ.val*(1-inner ℝ θ.val ω.val)-s*A θ.val ω.val := by
    have hh : 0 < h s θ.val := (by norm_num : (0:ℝ)<1/2).trans_le (hH θ).1
    have heq : inner ℝ θ.val (X s ω.val) / h s θ.val =
        inner ℝ θ.val ω.val+(s/h s θ.val)*A θ.val ω.val :=
      hPhase s θ.val ω.val hh.ne'
    have hm := (div_eq_iff hh.ne').1 heq
    have hs' : (s/h s θ.val)*h s θ.val = s := div_mul_cancel₀ _ hh.ne'
    rw [add_mul,mul_right_comm (s/h s θ.val),hs'] at hm
    rw [real_inner_comm θ.val (X s ω.val),hm]
    ring
  have hGap (θ ω : S) :
      (1/2)*(1-inner ℝ θ.val ω.val) ≤ h s θ.val-inner ℝ (X s ω.val) θ.val := by
    let y := inner ℝ θ.val ω.val
    have hyabs : |y| ≤ 1 := by
      simpa only [hn θ,hn ω,mul_one] using abs_real_inner_le_norm θ.val ω.val
    have hy : 0 ≤ 1-y := sub_nonneg.mpr ((le_abs_self y).trans hyabs)
    have ha : |A θ.val ω.val| ≤ C*(1-|y|) := hA θ.val ω.val (hn θ) (hn ω)
    have ha' : |A θ.val ω.val| ≤ C*(1-y) :=
      ha.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_abs_self y) 1) hC)
    have hsa : s*A θ.val ω.val ≤ (|s| * C)*(1-y) := by
      calc
        _ ≤ |s*A θ.val ω.val| := le_abs_self _
        _ ≤ |s| * (C*(1-y)) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ha' (abs_nonneg s)
        _ = _ := by ring
    have hlo : (1/2) ≤ h s θ.val-|s| * C := by
      have hsP : -(|s| * B) ≤ s*p θ.val := by
        have h0 : |s*p θ.val| ≤ |s| * B := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hV θ) (abs_nonneg s)
        exact (abs_le.mp h0).1
      change 1/2 ≤ 1+s*p θ.val-|s| * C
      rw [mul_add] at hSmall
      linarith only [hsP,hSmall]
    have hlo' := mul_le_mul_of_nonneg_right hlo hy
    rw [hEq]
    change (1/2)*(1-y) ≤ h s θ.val*(1-y)-s*A θ.val ω.val
    rw [sub_mul] at hlo'
    linarith only [hlo',hsa]
  have hOwned (ω : S) : X s ω.val ∈ K s := by
    intro θ
    have hyabs := abs_real_inner_le_norm θ.val ω.val
    rw [hn θ,hn ω,mul_one] at hyabs
    have hn0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
      (sub_nonneg.mpr ((le_abs_self _).trans hyabs))
    exact sub_nonneg.mp (hn0.trans (hGap θ ω))
  have hSelf (θ : S) : inner ℝ (X s θ.val) θ.val = h s θ.val := by
    have heq := hEq θ θ
    have hj : inner ℝ θ.val θ.val = 1 := by rw [real_inner_self_eq_norm_sq,hn θ,one_pow]
    have ha : A θ.val θ.val = 0 := by
      simp only [A,hj,sub_self,mul_zero,one_smul,map_zero,add_zero]
    rw [hj,sub_self,mul_zero,ha,mul_zero,sub_zero] at heq
    exact (sub_eq_zero.mp heq).symm
  refine ⟨hCompact,hConvex,hSym,hInt,hLow,hTop,?_,hGap,?_⟩
  · intro θ
    have hMax : IsGreatest ((fun x : E => inner ℝ x θ.val) '' K s) (h s θ.val) := by
      refine ⟨⟨X s θ.val,hOwned θ,hSelf θ⟩,?_⟩
      rintro r ⟨x,hx,rfl⟩
      exact hx θ
    exact ⟨hOwned θ,hSelf θ,hMax.csSup_eq⟩
  · intro θ ω hh'
    change X s (θ:E) = X s (ω:E) at hh'
    have hG := hGap θ ω
    rw [←hh',hSelf θ,sub_self] at hG
    have ht : ‖θ.val-ω.val‖^2 = 2*(1-inner ℝ θ.val ω.val) := by
      rw [norm_sub_sq_real,hn θ,hn ω]
      ring
    have hsq : ‖θ.val-ω.val‖^2 ≤ 0 := by linarith only [ht,hG]
    have hz : ‖θ.val-ω.val‖ = 0 := by
      by_contra hne
      exact (not_lt_of_ge hsq) (sq_pos_of_ne_zero hne)
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hz))

end TuranConvex
