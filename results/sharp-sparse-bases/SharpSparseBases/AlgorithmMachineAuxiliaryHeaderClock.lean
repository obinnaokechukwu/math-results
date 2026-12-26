module
public import SharpSparseBases.AlgorithmMachineAuxiliaryHeader
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryHeader
open SharpSparseBases.Algorithm RawArithmeticBudget AdaptiveRationalHost
open scoped BigOperators
def logBudget (h S:ℕ):ℕ:=(2*h+3)*S+2
def costBudget (h S:ℕ):ℕ:=2*h*(2*(logBudget h S+1)+1)
def augmentedBudget (h S:ℕ):ℕ:=S+costBudget h S
theorem weight_bound (h N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request):
    auxiliaryWeight h N m≤logBudget h (RawPadding.compactSize N m sizes qs):=by
  obtain ⟨hw,_,_,_,ha,_⟩:=AuxiliaryWeightMachine.width_fit h N m
  have hW:=AuxiliaryWeightBinary.weight_le_width (AuxiliaryWeightMachine.width h N m) h N m hw (by omega)
  have H:=RawPadding.shared_width_compact N m sizes qs
  exact hW.trans ((le_max_right _ _).trans H)

theorem cost_wire_bound {d:ℕ} (N m:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request):
    (AxisCompactWidth.costWire (fractions (d+2) N m)).length≤
      costBudget (d+2) (RawPadding.compactSize N m sizes qs):=by
  let h:=d+2
  let S:=RawPadding.compactSize N m sizes qs
  let fr:=fractions h N m
  have hW:=weight_bound h N m sizes qs
  have hn (x:ℕ) (hx:x∈AxisCompactWidth.rawNumbers fr):x≤logBudget h S:=by
    unfold AxisCompactWidth.rawNumbers at hx
    rw [List.mem_append] at hx
    rcases hx with hx|hx <;> obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
    · change (if i.val=0 then (1:ℤ) else Int.ofNat (auxiliaryWeight h N m)).toNat≤logBudget h S
      split
      · simp [logBudget]
      · simpa using hW
    · change 1≤_
      unfold logBudget;omega
  have hlen:(AxisCompactWidth.rawNumbers fr).length=2*h:=by simp [AxisCompactWidth.rawNumbers,h];omega
  have hF (x:ℕ) (hx:x∈AxisCompactWidth.rawNumbers fr):
      (FieldParse.wire (RawPadding.compactWord x)).length≤2*(logBudget h S+1)+1:=by
    have h:=hn x hx
    simp [FieldParse.wire,RawPadding.compactWord_length]
    have H:=Nat.log_le_self 2 x
    omega
  have H:=GridSiteClock.map_sum_bound (AxisCompactWidth.rawNumbers fr) (fun x=>(FieldParse.wire (RawPadding.compactWord x)).length)
    (2*(logBudget h S+1)+1) hF
  unfold AxisCompactWidth.costWire costBudget
  rw [List.length_flatMap,List.map_map]
  change ((AxisCompactWidth.rawNumbers fr).map (fun x=>(FieldParse.wire (RawPadding.compactWord x)).length)).sum≤_
  rw [hlen] at H
  exact H

theorem augmented_bound {d:ℕ} (N m:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request):
    AxisCompactWidth.augmentedSize N m sizes qs (fractions (d+2) N m)≤
      augmentedBudget (d+2) (RawPadding.compactSize N m sizes qs):=by
  unfold AxisCompactWidth.augmentedSize augmentedBudget
  exact Nat.add_le_add_left (cost_wire_bound N m sizes qs) _

theorem common_mono (h:ℕ) {S T:ℕ} (hst:S≤T):P_common h S≤P_common h T:=by
  unfold P_common baseBudget
  gcongr
  · unfold weightedBudget WeightedWidthMajorant.P_weighted
    apply WeightedWidthMajorant.scalar_le <;> unfold WeightedWidthMajorant.X <;> gcongr
  · unfold twoBudget TwoWidthMajorant.P_h2 TwoWidthMajorant.base
    gcongr
  · unfold gridBudget GridJobs.gridRawWord GridJobs.gridJobMajorant GridJobs.gridLocalWidth GridJobs.rawGridBound GridJobs.scoreWidth
    gcongr
  · unfold pivotBudget AxisCompactWidth.pivotWidth AxisSelectedWeight.sourceWidth X
    gcongr
  · unfold X;gcongr

theorem upper_mono (d:ℕ) {S T:ℕ} (hst:S≤T):upperWidth d S≤upperWidth d T:=by
  unfold upperWidth
  have H:=common_mono (d+2) hst
  gcongr

def widthBudget (d S:ℕ):ℕ:=2*upperWidth d (augmentedBudget (d+2) S)+1
theorem actual_width_bound {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request):
    let m:=qs.length
    let S:=RawPadding.compactSize N m sizes qs
    let fr:=fractions (d+2) N m
    2*weightedWidth N sizes qs fr+1≤widthBudget d S:=by
  intro m S fr
  let T:=AxisCompactWidth.augmentedSize N m sizes qs fr
  have hT:T≤augmentedBudget (d+2) S:=augmented_bound N m sizes qs
  have hS:S≤T:=by unfold S T AxisCompactWidth.augmentedSize;omega
  have H:=RawPadding.chooseWidth_bound (fun _=>P_common (d+2) T) N m sizes qs
  change weightedWidth N sizes qs fr≤_ at H
  have hU:weightedWidth N sizes qs fr≤upperWidth d T:=by
    apply H.trans
    unfold upperWidth
    have hmul:=Nat.mul_le_mul_left (2*(d+2)+4) hS
    change P_common (d+2) T+(2*(d+2)+4)*S+(d+2)+3≤_
    omega
  unfold widthBudget
  have h:=hU.trans (upper_mono d hT)
  omega

end SharpSparseBases.Algorithm.Binary.AuxiliaryHeader
