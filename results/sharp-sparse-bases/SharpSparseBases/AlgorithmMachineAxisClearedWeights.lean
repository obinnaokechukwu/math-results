module
public import SharpSparseBases.AlgorithmMachineWeightSource
import Mathlib.Tactic
/-! Common exact cost denominator uses one input fraction per axis rather
than one per alphabet label. This representation is smaller but has
the same literal rational value for every label, including the fixed
row cost one. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisClearedWeights
open SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N:ℕ} {Z:Fin d→Type}
def axisOf:Recount.Label R N Z→Fin (d+2)
  | .inl _=>0
  | .inr (.inl ⟨i,_⟩)=>i.castSucc.succ
  | .inr (.inr _)=>Fin.last (d+1)
def common (fr:Fin (d+2)→Fraction):ℕ:=∏ i,(fr i).denominator
def cleared (fr:Fin (d+2)→Fraction) (i:Fin (d+2)):ℕ:=
  (fr i).numerator.toNat*∏j∈Finset.univ.erase i,(fr j).denominator
theorem common_pos (fr:Fin (d+2)→Fraction):0<common fr:=by
  unfold common
  exact Finset.prod_pos fun i _=>(fr i).positive
theorem cleared_exact (fr:Fin (d+2)→Fraction) (i:Fin (d+2)) (h:0≤(fr i).numerator):
    (cleared fr i:ℚ)/common fr=(fr i).value:=by
  have hprod:(fr i).denominator*(∏j∈Finset.univ.erase i,(fr j).denominator)=common fr:=
    Finset.mul_prod_erase (Finset.univ:Finset (Fin (d+2))) (fun j=>(fr j).denominator) (Finset.mem_univ i)
  have hp:0<(∏j∈Finset.univ.erase i,(fr j).denominator:ℕ):=
    Finset.prod_pos fun j _=>(fr j).positive
  rw [cleared,←hprod,TrialBest.fraction_value_nat _ h]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hp.ne')]
def axisWeight (fr:Fin (d+2)→Fraction) (q:Recount.Label R N Z):ℕ:=cleared fr (axisOf q)
theorem exact_table (fr:Fin (d+2)→Fraction) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1)
    (hmid:∀i,(fr i.castSucc.succ).value=costMid i)
    (hlast:(fr (Fin.last (d+1))).value=costLast):
    0<common fr ∧∀q:Recount.Label R N Z,(axisWeight fr q:ℚ)/common fr=WeightScan.labelCost costMid costLast q:=by
  refine ⟨common_pos fr,fun q=>?_⟩
  unfold axisWeight
  rw [cleared_exact fr _ (hn _)]
  cases q with
  | inl q=>exact hrow
  | inr q=>cases q with
    | inl q=>exact hmid q.1
    | inr q=>exact hlast
end SharpSparseBases.Algorithm.Binary.AxisClearedWeights
