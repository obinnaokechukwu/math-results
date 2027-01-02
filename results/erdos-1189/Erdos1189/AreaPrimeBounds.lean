module
public import Erdos1189.WeightedPrimeAsymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

/-- Single global bound, including the finite initial interval, coming
from the actual PNT and monotonicity of the prime roster. -/
theorem primeCountStep_global_upper :
    ∃ C:ℝ,0≤C∧∀ x:ℝ,5≤x→primeCountStep x≤C*(x/Real.log x) := by
  have he := (tendsto_order.mp primeCountStep_ratio).2 2 (by norm_num)
  obtain ⟨B,hB⟩:=eventually_atTop.mp he
  let D:=max 5 B
  let C:=max 2 (primeCountStep D)
  refine ⟨C, (by unfold C; exact (by norm_num:0≤(2:ℝ)).trans (le_max_left _ _)),?_⟩
  intro x hx
  have hx0:0<x:=by linarith
  have hlog:0<Real.log x:=Real.log_pos (by linarith)
  have hb:1≤x/Real.log x:=by
    apply (le_div_iff₀ hlog).mpr
    have h:=Real.log_le_sub_one_of_pos hx0
    linarith
  by_cases hd:D≤x
  · have h:=hB x ((le_max_right _ _).trans hd)
    have h' := (div_lt_iff₀ (div_pos hx0 hlog)).mp h
    exact h'.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h:=primeCountStep_mono (le_of_not_ge hd)
    calc
      _ ≤ primeCountStep D := h
      _ ≤ C := le_max_right _ _
      _ ≤ C*(x/Real.log x) := by
        have hc:0≤C:=(by norm_num:0≤(2:ℝ)).trans (le_max_left _ _)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hc

theorem weightedPrimeSum_le_count {x:ℝ} (hx:0≤x) :
    weightedPrimeSum x≤x*primeCountStep x := by
  unfold weightedPrimeSum primeCountStep
  rw [←Nat.primesLE_card_eq_primeCounting]
  calc
    _ ≤ ∑ p∈Nat.primesLE ⌊x⌋₊,x := by
      apply Finset.sum_le_sum
      intro p hp
      have hh:(p:ℝ)≤x := (Nat.le_floor_iff hx).mp (Nat.mem_primesLE.mp hp).1
      linarith
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

end Erdos1189
