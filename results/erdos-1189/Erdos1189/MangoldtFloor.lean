module
public import Erdos1189.MangoldtFloorFinite
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

/-- A uniform two-sided logarithmic estimate for the Mangoldt harmonic
sum. The only analytic inputs are the already-proved explicit Chebyshev
bound and logarithm sum bounds. -/
theorem mangoldtHarmonic_log {N : ℕ} (hN : 1≤N) :
    Real.log (N:ℝ)-1 ≤ mangoldtHarmonic N ∧
      mangoldtHarmonic N ≤ Real.log (N:ℝ)+Real.log 4+4 := by
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  have hI : Ioc 0 N = Icc 1 N := by
    ext n;rw [mem_Ioc,mem_Icc];omega
  have hLo := Real.le_sum_log_nat N
  rw [hI] at hLo
  have hHi := Real.sum_log_le' (x:=(N:ℝ)) (by exact_mod_cast hN)
  rw [Nat.floor_natCast,hI] at hHi
  have hCheb := Chebyshev.psi_le_const_mul_self (x:=(N:ℝ)) hN0.le
  unfold Chebyshev.psi at hCheb
  rw [Nat.floor_natCast,hI] at hCheb
  obtain ⟨h1,h2⟩ := mangoldt_floor_error N
  constructor
  · apply (mul_le_mul_iff_left₀ hN0).mp
    nlinarith
  · apply (mul_le_mul_iff_left₀ hN0).mp
    nlinarith

end Erdos1189
