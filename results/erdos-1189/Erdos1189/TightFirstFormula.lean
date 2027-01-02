module
public import Erdos1189.TightReciprocalUpper
public import Erdos1189.TightScaledWitness
public import Erdos1189.TightPrimeWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

theorem fullPrimeSum_floor (x:ℝ) : fullPrimeSum (⌊x⌋₊:ℝ)=fullPrimeSum x := by
  unfold fullPrimeSum
  rw [Nat.floor_natCast]

/-- Arbitrarily close lower bound supplied by the same exact tight roster;
the lower cutoff fraction is chosen before k tends to infinity. -/
theorem tight_reciprocal_lower_eventually (ε:ℝ) (he:0<ε) : ∀ᶠ k:ℕ in atTop,
    ∃ S∈tightRoster k,fullPrimeSum (reciprocalScale (k:ℝ))-ε≤(reciprocalWeight S:ℝ) := by
  let δ:=min (1/4:ℝ) (ε/64)
  have hδ:0<δ:=lt_min (by norm_num) (by linarith)
  have hδ4:δ≤1/4:=min_le_left _ _
  have hδε:δ≤ε/64:=min_le_right _ _
  let a:=1-δ
  have ha:0<a:=by dsimp [a];linarith
  have ha1:a<1:=by dsimp [a];linarith
  have hWindowBound:(8/a)*(1-a)≤ε/2 := by
    have h1 :(8/a)*(1-a)=8*δ/a:=by dsimp [a];ring
    rw [h1]
    apply (div_le_iff₀ ha).mpr
    dsimp only [a]
    nlinarith [mul_le_mul_of_nonneg_left hδ4 he.le]
  have hNat:Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hY:=reciprocalScale_atTop.comp hNat
  have hYscaled:Tendsto (fun k:ℕ=>a*reciprocalScale (k:ℝ)) atTop atTop:=hY.const_mul_atTop ha
  have hFloor:Tendsto (fun k:ℕ=>⌊a*reciprocalScale (k:ℝ)⌋₊) atTop atTop:=tendsto_nat_floor_atTop.comp hYscaled
  have hWin:=hY (fullPrimeSum_window a ha ha1)
  have hLoss:=Metric.tendsto_nhds.mp (cutoffDigit_loss_tendsto.comp hFloor) (ε/2) (by linarith)
  filter_upwards [tight_scaled_witness_eventually a ha ha1,hWin,hLoss] with k hk hWin hLoss
  obtain ⟨S,hI,hCard,hCost,hW⟩:=hk
  refine ⟨S,(tightRoster_spec k S).mpr ⟨hI,hCard,hCost⟩,?_⟩
  let X:=⌊a*reciprocalScale (k:ℝ)⌋₊
  have hWreal:(digitHarmonicSum (cutoffPeriod X):ℝ)≤(reciprocalWeight S:ℝ):=by exact_mod_cast hW
  change dist (fullPrimeSum (X:ℝ)-(digitHarmonicSum (cutoffPeriod X):ℝ)) 0<ε/2 at hLoss
  rw [Real.dist_eq,sub_zero,fullPrimeSum_floor] at hLoss
  have hWin' := hWin.trans hWindowBound
  change fullPrimeSum (reciprocalScale (k:ℝ))-fullPrimeSum (a*reciprocalScale (k:ℝ))≤ε/2 at hWin'
  linarith [(abs_lt.mp hLoss).2]

/-- The first, o(1)-accurate statement of manuscript Theorem 10.2, with the
actual maximum over irreducible sets satisfying equality in Simpson. -/
theorem tight_reciprocal_first_formula :
    Tendsto (fun k:ℕ=>(enumeratedTightR k:ℝ)-fullPrimeSum (reciprocalScale (k:ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [tight_reciprocal_lower_eventually (ε/2) (by linarith),
    tight_reciprocal_upper_eventually (ε/2) (by linarith)] with k hlo hhi
  obtain ⟨S,hS,hW⟩:=hlo
  have hLower:(reciprocalWeight S:ℝ)≤(enumeratedTightR k:ℝ):=by exact_mod_cast tightR_lower k S hS
  obtain ⟨T,hT,hMax⟩:=tightR_attains k ⟨S,hS⟩
  have hUpper:=hhi T hT
  rw [←hMax] at hUpper
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

end Erdos1189
