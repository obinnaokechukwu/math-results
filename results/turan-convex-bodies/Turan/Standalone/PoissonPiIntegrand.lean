module
public import Turan.Standalone.PoissonDampedPhase

open scoped BigOperators

namespace TuranLiteralPoisson

@[expose] public noncomputable def poissonPiIntegrand {d : ℕ} (a : ℝ) (z y : Fin d → ℝ) : ℂ :=
  ∏ i : Fin d, damped1D a (z i) (y i)

public theorem poissonPi_zero_freq {d : ℕ} (a : ℝ) (y : Fin d → ℝ) :
    poissonPiIntegrand a 0 y = ∏ i : Fin d, (Real.exp (-a * |y i|) : ℂ) := by
  simp [poissonPiIntegrand, damped1D]
end TuranLiteralPoisson
