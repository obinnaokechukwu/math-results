module
public import SharpSparseBases.AlgorithmMachineRawRationalGlobal
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawRationalGlobal
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource
variable {d R N:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem values_source (order:∀i,List (Z i)) (fr:Fin (d+2)→Fraction):
    RawRationalCosts.values (axisSizes R N order) fr =
      (GreedyBox.canonicalOrder (R:=R) (N:=N) order).map (axisWeight fr):=by
  unfold RawRationalCosts.values AxisClearedCostWire.costs GreedyBox.canonicalOrder
  rw [List.ofFn_succ,List.ofFn_succ',List.flatten_cons,List.concat_eq_append,List.flatten_append]
  simp only [List.flatten_singleton,List.map_append,List.map_ofFn,List.map_flatten,List.map_map,Function.comp_def]
  simp only [axisSizes,Fin.cases_zero,Fin.cases_succ,Fin.lastCases_last,Fin.lastCases_castSucc,
    axisWeight,axisOf,List.ofFn_const]
  have H (i:Fin d) (xs:List (Z i)):(xs.map (fun _=>cleared fr i.castSucc.succ))=List.replicate xs.length (cleared fr i.castSucc.succ):=by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simp [ih,List.replicate_succ]
  have hmid:(List.ofFn fun i:Fin d=>List.replicate (order i).length (cleared fr i.castSucc.succ))=
      (List.ofFn fun i:Fin d=>List.map (fun _=>cleared fr i.castSucc.succ) (order i)):=by
    apply congrArg List.ofFn
    funext i
    exact (H i (order i)).symm
  rw [hmid,List.append_assoc];rfl

omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem actual_weight_values (order:∀i,List (Z i)) (fr:Fin (d+2)→Fraction) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1)
    (hmid:∀i,(fr i.castSucc.succ).value=costMid i) (hlast:(fr (Fin.last (d+1))).value=costLast):
    0<common fr ∧
    (RawRationalCosts.values (axisSizes R N order) fr).map (fun n:ℕ=>(n:ℚ)/common fr)=
      (GreedyBox.canonicalOrder (R:=R) (N:=N) order).map (WeightScan.labelCost costMid costLast):=by
  obtain ⟨hD,hq⟩:=AxisClearedWeights.exact_table (R:=R) (N:=N) (Z:=Z) fr costMid costLast hn hrow hmid hlast
  refine ⟨hD,?_⟩
  rw [values_source,List.map_map]
  apply List.map_congr_left
  intro q hq'
  exact hq q
end SharpSparseBases.Algorithm.Binary.RawRationalGlobal
