module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

public section
open MeasureTheory

namespace TuranConvex

/-- Bounded evaluation of the exact supplied normalized nonnegative kernel.
This proof does not import its geometric construction or its measure model. -/
theorem compareShapeVariation_normalizedWeight_evaluationContraction
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T]
    [BorelSpace T] (σ : Measure T) [IsFiniteMeasure σ] (K : C(T,ℝ))
    (hK : ∀ y, 0 ≤ K y) (hZ : 0 < ∫ y, K y ∂σ) :
    let Z := ∫ y, K y ∂σ
    ∃ L : C(T,ℝ) →L[ℝ] ℝ,
      (∀ f, L f = (∫ y, K y * f y ∂σ) / Z) ∧ (∀ f, ‖L f‖ ≤ ‖f‖) := by
  let Z := ∫ y, K y ∂σ
  have hKi : Integrable K σ :=
    K.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
  have hInt (f : C(T,ℝ)) : Integrable (fun y => K y * f y) σ :=
    (K.continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let A : C(T,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (∫ y, K y * f y ∂σ) / Z
      map_add' := by
        intro f g
        change (∫ y, K y * (f y + g y) ∂σ) / Z =
          (∫ y, K y * f y ∂σ) / Z + (∫ y, K y * g y ∂σ) / Z
        simp_rw [mul_add]
        rw [integral_add (hInt f) (hInt g), add_div]
      map_smul' := by
        intro r f
        change (∫ y, K y * (r * f y) ∂σ) / Z = r * ((∫ y, K y * f y ∂σ) / Z)
        have heq : (fun y => K y * (r * f y)) = (fun y => r * (K y * f y)) := by
          funext y
          ring
        rw [heq, integral_const_mul]
        ring }
  have hBound (f : C(T,ℝ)) : ‖A f‖ ≤ 1 * ‖f‖ := by
    change ‖(∫ y, K y * f y ∂σ) / Z‖ ≤ 1 * ‖f‖
    rw [one_mul, Real.norm_eq_abs, abs_div, abs_of_pos hZ]
    apply (div_le_iff₀ hZ).2
    have hh : ∀ᵐ y ∂σ, ‖K y * f y‖ ≤ K y * ‖f‖ := Filter.Eventually.of_forall (fun y => by
      rw [norm_mul, Real.norm_eq_abs (K y), abs_of_nonneg (hK y)]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f y) (hK y))
    calc
      _ ≤ ∫ y, K y * ‖f‖ ∂σ := norm_integral_le_of_norm_le (hKi.mul_const _) hh
      _ = Z * ‖f‖ := integral_mul_const _ _
      _ = _ := mul_comm _ _
  exact ⟨A.mkContinuous 1 hBound, (fun _ => rfl), fun f => by
    rw [LinearMap.mkContinuous_apply]
    simpa only [one_mul] using hBound f⟩

end TuranConvex
