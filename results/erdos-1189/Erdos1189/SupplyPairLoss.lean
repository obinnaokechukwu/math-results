module
public import Erdos1189.SupplyMultipleLoss
public import Erdos1189.SupplyRetainedCoverage
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset

theorem supply_mass_index_union_le {ι:Type*} [DecidableEq ι]
    (D:Finset ι) (F:ι→Finset ℕ) :
    reciprocalMass (D.biUnion F)≤∑ i∈D,reciprocalMass (F i) := by
  classical
  induction D using Finset.induction_on with
  | empty=>simp [reciprocalMass]
  | @insert a D ha ih=>
    rw [biUnion_insert,sum_insert ha]
    exact (reciprocalMass_union_le _ _).trans (add_le_add_right ih _)

/-- Indexed divisibility loss also counts repeated or coincident
obstructions safely, which is essential for within-bin pairs. -/
theorem supply_indexed_divisibility_loss {ι:Type*} [DecidableEq ι]
    (X:ℕ) (D:Finset ι) (d:ι→ℕ) (hd:∀ i∈D,0<d i)
    (T:Finset ℕ) (hT:T⊆D.biUnion (fun i=>largeMultiples X (d i))) :
    (T.card:ℝ)≤(X:ℝ)*(∑ i∈D,1/(d i:ℝ)) ∧
    reciprocalMass T≤cutoffHarmonic X*(∑ i∈D,1/(d i:ℝ)) := by
  constructor
  · have hc:T.card≤∑ i∈D,(largeMultiples X (d i)).card:=(card_le_card hT).trans card_biUnion_le
    have hcR:(T.card:ℝ)≤∑ i∈D,((largeMultiples X (d i)).card:ℝ):=by exact_mod_cast hc
    rw [mul_sum]
    exact hcR.trans (sum_le_sum fun i hi=>by
      simpa only [div_eq_mul_inv,one_mul] using largeMultiples_card_real (X:=X) (hd i hi))
  · have hm:reciprocalMass T≤∑ i∈D,reciprocalMass (largeMultiples X (d i)):=
      (reciprocalMass_mono hT).trans (supply_mass_index_union_le _ _)
    rw [mul_sum]
    exact hm.trans (sum_le_sum fun i hi=>by
      simpa only [div_eq_mul_inv,one_mul] using largeMultiples_mass_upper (X:=X) (hd i hi))

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] {h b:ℕ}

abbrev SupplyBinPair := Σ a:I,Q a×Q a

noncomputable def supplyBinPairDivisors (p:ConstructionCoordinate I Q h b→ℕ) :
    SupplyBinPair (Q:=Q)→ℕ := fun z=>p (.prime z.1 z.2.1)*p (.prime z.1 z.2.2)

noncomputable def supplyBinPairRoster (x:ℕ) (p:ConstructionCoordinate I Q h b→ℕ) : Finset ℕ :=
  (univ:Finset (SupplyBinPair (Q:=Q))).biUnion (fun z=>largeMultiples x (supplyBinPairDivisors p z))

/-- Genuine within-bin loss, even allowing coincident pairs to enlarge
the bound. The normalized coefficient is the sum of the squares of
actual prime reciprocal sums in the retained bins. -/
theorem supply_bin_pair_loss (X:ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
    (hPrime:∀ i,(p i).Prime) :
    ((supplyBinPairRoster X p).card:ℝ)≤(X:ℝ)*
      (∑ a:I,(∑ q:Q a,1/(p (.prime a q):ℝ))^2) ∧
    reciprocalMass (supplyBinPairRoster X p)≤cutoffHarmonic X*
      (∑ a:I,(∑ q:Q a,1/(p (.prime a q):ℝ))^2) := by
  have hh:=supply_indexed_divisibility_loss X (univ:Finset (SupplyBinPair (Q:=Q)))
    (supplyBinPairDivisors p) (fun z _=>Nat.mul_pos (hPrime _).pos (hPrime _).pos)
    (supplyBinPairRoster X p) Subset.rfl
  have hEq : (∑ z:SupplyBinPair (Q:=Q),1/(supplyBinPairDivisors p z:ℝ))=
      ∑ a:I,(∑ q:Q a,1/(p (.prime a q):ℝ))^2 := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type,pow_two,mul_sum]
    apply sum_congr rfl
    intro q _
    rw [sum_mul]
    apply sum_congr rfl
    intro t _
    unfold supplyBinPairDivisors
    rw [Nat.cast_mul]
    ring
  rw [hEq] at hh
  exact hh

end Erdos1189
