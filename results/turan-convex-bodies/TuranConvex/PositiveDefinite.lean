module
public import TuranConvex.Interface
import all TuranConvex.Interface

public section
open scoped ComplexOrder

namespace TuranConvex

/-- Enlarging the prescribed support preserves each admissible test. -/
theorem admissible_mono {d : ℕ} {U V : Set (Ambient d)} {f : Ambient d → ℂ}
    (hUV : U ⊆ V) (hf : Admissible U f) : Admissible V f := by
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.trans hUV⟩

/-- Every integral value feasible with support in the smaller set is feasible
with the identical witness in the larger support set. -/
theorem objectiveValues_mono {d : ℕ} {U V : Set (Ambient d)}
    (hUV : U ⊆ V) : ObjectiveValues U ⊆ ObjectiveValues V := by
  rintro r ⟨f, hf, rfl⟩
  exact ⟨f, admissible_mono hUV hf, rfl⟩

end TuranConvex

namespace TuranConvex

/-- Every positive definite kernel takes conjugate values at opposite points. -/
theorem positiveDefinite_neg {d : ℕ} {f : Ambient d → ℂ}
    (hf : PositiveDefinite f) (x : Ambient d) : f (-x) = star (f x) := by
  have hM := (hf 2 (![x, 0] : Fin 2 → Ambient d)).isHermitian.apply 1 0
  simpa [Matrix.of_apply] using hM.symm

/-- A normalized admissible test has pointwise norm at most one. -/
theorem admissible_norm_le_one {d : ℕ} {U : Set (Ambient d)} {f : Ambient d → ℂ}
    (hf : Admissible U f) (x : Ambient d) : ‖f x‖ ≤ 1 := by
  have hM := (hf.2.1 2 (![x, 0] : Fin 2 → Ambient d)).det_nonneg
  rw [Matrix.det_fin_two] at hM
  simp [Matrix.of_apply, hf.2.2.1, positiveDefinite_neg hf.2.1 x,
    Complex.mul_conj'] at hM
  have hr : ‖f x‖ ^ 2 ≤ 1 := by exact_mod_cast hM
  nlinarith [norm_nonneg (f x)]

end TuranConvex
