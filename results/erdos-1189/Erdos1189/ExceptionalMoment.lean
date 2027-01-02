module
public import Erdos1189.SlotDeficit
public import Erdos1189.PhysicalMomentCount
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Markov's inequality on the exact finite conditional sample space,
applied to the actual nonnegative high moment. -/
theorem finite_high_moment_markov {W:Type*} [Fintype W]
    (mass X:W → ℝ) (hm:∀ w,0≤mass w) (hX:∀ w,0≤X w)
    (m:ℕ) {L H:ℝ} (hL:0<L)
    (hH:(∑ w:W,mass w*(X w)^m)≤H) :
    (∑ w:W,if L<X w then mass w else 0)≤H/L^m := by
  apply (le_div_iff₀ (pow_pos hL _)).2
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun w _=>by
    by_cases h:L<X w
    · rw [ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le h.le _) (hm w)
    · rw [ite_eq_right h,zero_mul]
      exact mul_nonneg (hm w) (pow_nonneg (hX w) _))).trans hH

/-- The common bad event for all large parts J, independent of the
subsequent choices of any large code or switch symbol. -/
theorem common_exception_bound {W J:Type*} [Fintype W] [Fintype J]
    (mass:W → ℝ) (hm:∀ w,0≤mass w) (X:J → W → ℝ) (hX:∀ j w,0≤X j w)
    (m:ℕ) {L H:ℝ} (hL:0<L)
    (hH:∀ j,(∑ w:W,mass w*(X j w)^m)≤H) :
    (∑ w:W,if (∃ j,L<X j w) then mass w else 0)≤
      (Fintype.card J:ℝ)*H/L^m := by
  have h := finitePatternUnion_bound mass hm (fun j w=>L<X j w)
  refine h.trans ?_
  calc
    _ ≤ ∑ _j:J,H/L^m :=
      Finset.sum_le_sum (fun j _=>finite_high_moment_markov mass (X j) hm (hX j) m hL (hH j))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_assoc]

/-- Averaging conditional high moments preserves a uniform bound,
with the actual independent code distribution normalized to one. -/
theorem average_conditional_moment {C W:Type*} [Fintype C] [Fintype W]
    (codeMass:C → ℝ) (conditionalMass:C → W → ℝ) (X:W → ℝ)
    (hc:∀ c,0≤codeMass c) (hct:∑ c,codeMass c=1)
    (m:ℕ) (H:ℝ)
    (hH:∀ c,(∑ w:W,conditionalMass c w*(X w)^m)≤H) :
    (∑ c:C,∑ w:W,(codeMass c*conditionalMass c w)*(X w)^m)≤H := by
  calc
    _ = ∑ c:C,codeMass c*(∑ w:W,conditionalMass c w*(X w)^m) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      exact mul_assoc _ _ _
    _ ≤ ∑ c:C,codeMass c*H :=
      Finset.sum_le_sum (fun c _=>mul_le_mul_of_nonneg_left (hH c) (hc c))
    _ = H := by rw [←Finset.sum_mul,hct,one_mul]

end Erdos1189
