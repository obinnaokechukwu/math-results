module
public import Erdos1189.AvailableCardError
public import Erdos1189.RelaxedSmoothLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

theorem cutoffHarmonic_mono {a b:ℕ} (h:a≤b) : cutoffHarmonic a≤cutoffHarmonic b := by
  unfold cutoffHarmonic
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn;exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans h⟩
  · intro n _ _
    positivity

theorem largeMultiples_card_real {X d:ℕ} (hd:0<d) :
    ((largeMultiples X d).card:ℝ)≤(X:ℝ)/(d:ℝ) := by
  rw [card_largeMultiples hd]
  have h:=Nat.floor_le (by positivity :0≤(X:ℝ)/(d:ℝ))
  rw [Nat.floor_div_natCast,Nat.floor_natCast] at h
  exact h

theorem largeMultiples_mass_upper {X d:ℕ} (hd:0<d) :
    reciprocalMass (largeMultiples X d)≤cutoffHarmonic X/(d:ℝ) := by
  rw [largeMultiples_mass hd]
  exact div_le_div_of_nonneg_right (cutoffHarmonic_mono (Nat.div_le_self _ _)) (by positivity)

/-- Genuine count and reciprocal loss for the union of any actual
divisibility obstructions. The weights are exact sums over discarded
integer classes, not a modelled loss. -/
theorem supply_divisibility_loss (X:ℕ) (D:Finset ℕ) (hD:∀ d∈D,0<d)
    (T:Finset ℕ) (hT:T⊆D.biUnion (largeMultiples X)) :
    (T.card:ℝ)≤(X:ℝ)*(∑ d∈D,1/(d:ℝ)) ∧
    reciprocalMass T≤cutoffHarmonic X*(∑ d∈D,1/(d:ℝ)) := by
  constructor
  · have hC:T.card≤∑ d∈D,(largeMultiples X d).card:=(card_le_card hT).trans card_biUnion_le
    have hC':(T.card:ℝ)≤∑ d∈D,((largeMultiples X d).card:ℝ):=by exact_mod_cast hC
    rw [mul_sum]
    refine hC'.trans (sum_le_sum fun d hd=>?_ )
    simpa only [div_eq_mul_inv,one_mul] using largeMultiples_card_real (X:=X) (hD d hd)
  · have hM:reciprocalMass T≤∑ d∈D,reciprocalMass (largeMultiples X d) :=
      (reciprocalMass_mono hT).trans (reciprocalMass_biUnion_le D (largeMultiples X))
    rw [mul_sum]
    refine hM.trans (sum_le_sum fun d hd=>?_ )
    simpa only [div_eq_mul_inv,one_mul] using largeMultiples_mass_upper (X:=X) (hD d hd)

/-- The harmonic cost of omitting distinct integers above the
mandatory threshold is logarithmic in the ratio of endpoints. -/
theorem supply_upper_tail_mass (X:ℕ) (a:ℝ) (ha:1≤a) (haX:a≤X)
    (T:Finset ℕ) (hT:∀ n∈T,a<(n:ℝ)∧n≤X) :
    reciprocalMass T≤1+Real.log (X:ℝ)-Real.log a := by
  let A:=⌊a⌋₊
  have ha0:0≤a:=by linarith
  have hsub:T⊆Icc (A+1) X:=by
    intro n hn
    refine mem_Icc.mpr ⟨?_,(hT n hn).2⟩
    have hh:(A:ℝ)≤a:=Nat.floor_le ha0
    have hlt:(A:ℝ)<n:=hh.trans_lt (hT n hn).1
    exact_mod_cast hlt
  have hAX:A≤X:=by
    have hh:=Nat.floor_le_floor haX
    simpa only [Nat.floor_natCast] using hh
  have hS : (Icc 1 X)\(Icc 1 A)=Icc (A+1) X:=by
    ext n
    simp only [mem_sdiff,mem_Icc]
    omega
  have hH:=sum_sdiff (f:=fun n:ℕ=>1/(n:ℝ))
    (show Icc 1 A⊆Icc 1 X from fun n hn=>mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hAX⟩)
  rw [hS] at hH
  change reciprocalMass (Icc (A+1) X)+cutoffHarmonic A=cutoffHarmonic X at hH
  have hX1:1≤(X:ℝ):=ha.trans haX
  have hXh:=cutoffHarmonic_real_bounds hX1
  rw [Nat.floor_natCast] at hXh
  have hAh:Real.log a≤cutoffHarmonic A:=(cutoffHarmonic_real_bounds ha).1
  have hMt:=reciprocalMass_mono hsub
  linarith [hXh.2]

end Erdos1189
