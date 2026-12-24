module
public import Turan.Standalone.PoissonCauchyFiniteCut
public import Turan.Standalone.PoissonCutoff

open Filter MeasureTheory Set
open scoped Topology

namespace TuranLiteralPoisson

public theorem cauchy_unit_mass :
    Integrable (fun x : ℝ => (1 / (1 + x ^ 2)) / Real.pi) ∧
    (∫ x : ℝ, (1 / (1 + x ^ 2)) / Real.pi) = 1 := by
  change Integrable cauchyR ∧ (∫ x, cauchyR x) = 1
  obtain ⟨hfc, hfi, hB, hLim₁⟩ := cauchy_symmetric_cutoff_facts
  have hs (n : ℕ) : MeasurableSet (cauchyCut n) := measurableSet_Ioc
  have hm : Monotone cauchyCut := by
    intro n m hnm x hx
    have h : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    exact ⟨(neg_le_neg h).trans_lt hx.1, hx.2.trans h⟩
  have hcover (x : ℝ) : ∃ n, x ∈ cauchyCut n := by
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hneg : -(n : ℝ) < x :=
      (neg_lt_neg ((neg_le_abs x).trans_lt hn)).trans_eq (neg_neg x)
    exact ⟨n, hneg, (le_abs_self x).trans hn.le⟩
  obtain ⟨hI, hL⟩ := integrable_and_integral_tendsto_of_cutoff
    hfc.stronglyMeasurable hs hm hcover hfi hB
  exact ⟨hI, tendsto_nhds_unique hL hLim₁⟩
end TuranLiteralPoisson
