module
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

open MeasureTheory Function

namespace TuranConvex

/-- Orthogonality of every section of a continuous finite-angular kernel
cancels the actual double-integral row. This is the exact Fubini
step in the direct polynomial centre, with no weak convergence. -/
public theorem compact_kernel_orthogonal_integral_zero
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (p g : X → ℝ) (J : X → X → ℝ)
    (hp : Continuous p) (hg : Continuous g) (hJ : Continuous (uncurry J))
    (hOrth : ∀ y, (∫ x, p x*J x y ∂μ)=0) :
    (∫ x, p x*(∫ y,J x y*g y ∂μ) ∂μ)=0 := by
  let f (x y : X) := p x*J x y*g y
  have hf : Continuous (uncurry f) := by
    change Continuous (fun z : X×X => p z.1*J z.1 z.2*g z.2)
    exact ((hp.comp continuous_fst).mul hJ).mul (hg.comp continuous_snd)
  calc
    _ = ∫ x, (∫ y,f x y ∂μ) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        change p x*(∫ y,J x y*g y ∂μ)=∫ y,f x y ∂μ
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun y => by
          dsimp only [f]
          rw [mul_assoc]))
    _ = ∫ y, (∫ x,f x y ∂μ) ∂μ :=
      integral_integral_swap_of_hasCompactSupport hf (HasCompactSupport.of_compactSpace _)
    _ = ∫ _y:X, (0:ℝ) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        change (∫ x,p x*J x y*g y ∂μ)=0
        rw [integral_mul_const,hOrth y,zero_mul])
    _ = 0 := integral_zero _ _

end TuranConvex
