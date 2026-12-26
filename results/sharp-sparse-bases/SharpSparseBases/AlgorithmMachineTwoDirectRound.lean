module
public import SharpSparseBases.AlgorithmMachineTwoDirectQueue
public import SharpSparseBases.AlgorithmMachineRoundActualSource
public import SharpSparseBases.AlgorithmMachinePivotDirectTwoCore

/-! Direct H2 physical feedback: literal reverse sample/pivot/singleton
queues use the already verified actual original request recount and
stable least cost-per-new-mark selector, with unit integral weights.
No supplied trial marks or favourable candidate are required. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectFeedback
open Turing ConditionalTM2
open SharpSparseBases.Algorithm
open PivotAttemptCycle (twoOrder directIncidence)
variable {N r:ℕ}
def order (N:ℕ):List (Recount.Label N N TwoZ):=GreedyBox.canonicalOrder twoOrder
def width (N r:ℕ):ℕ:=2*N+r+2
theorem order_complete (N:ℕ):∀ q,q∈order N:=RawSmallSource.canonical_complete twoOrder (fun i=>Fin.elim0 i)
theorem order_nodup (N:ℕ):(order N).Nodup:=RoundFeedbackKernel.canonical_nodup twoOrder (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
theorem order_length (N:ℕ):(order N).length=2*N:=by
  rw [order,PivotAttemptCycle.two_labels]
  simp;omega
theorem unit_weight (q:Recount.Label N N TwoZ):
    (1:ℚ)/1=WeightScan.labelCost (fun i:Fin 0=>Fin.elim0 i) 1 q:=by
  cases q with
  | inl x=>norm_num [WeightScan.labelCost]
  | inr q=>cases q with
    | inl p=>exact Fin.elim0 p.1
    | inr y=>norm_num [WeightScan.labelCost]
theorem dot_bound (B:TwoBox N N) :
    WeightScan.clearedDot (order N) B (fun _=>1)≤2*N:=by
  have h:=WeightScan.clearedDot_exact (order N) (order_complete N) (order_nodup N) B (fun _=>1) 1 (by decide)
       (fun i:Fin 0=>Fin.elim0 i) 1 unit_weight
  have hcost:gridBoxCost (fun i:Fin 0=>Fin.elim0 i) 1 B=((B.rows.card+B.last.card:ℕ):ℚ):=by
    simp [gridBoxCost]
  rw [hcost] at h
  simp only [Nat.cast_one,div_one] at h
  have he:WeightScan.clearedDot (order N) B (fun _=>1)=B.rows.card+B.last.card:=by exact_mod_cast h
  have h1:=Finset.card_le_univ B.rows
  have h2:=Finset.card_le_univ B.last
  simp only [Fintype.card_fin] at h1 h2
  omega
theorem num_fit (S:Finset (Fin r)) (t:TwoTrial N r N):
    (ClearedRound.sourceRecord (order N) (fun _=>1) 1 S t).num<2^(width N r):=by
  change WeightScan.clearedDot _ _ _<_
  exact (dot_bound t.box).trans_lt ((show 2*N≤width N r by unfold width;omega).trans_lt Nat.lt_two_pow_self)
theorem den_fit (S:Finset (Fin r)) (t:TwoTrial N r N):
    (ClearedRound.sourceRecord (order N) (fun _=>1) 1 S t).den<2^(width N r):=by
  simp only [ClearedRound.sourceRecord,Nat.one_mul]
  have h:=Finset.card_le_univ (newlyServed S t)
  simp only [Fintype.card_fin] at h
  exact h.trans_lt ((show r≤width N r by simp [width];omega).trans_lt Nat.lt_two_pow_self)
theorem source_payload (B:TwoBox N N):
    Recount.sourceRow (order N) B=Bitmap.mask B.rows++Bitmap.mask B.last:=by
  rw [order,GreedyBox.boxMask_order]
  simp [GreedyBox.middleMask]
def ts (T:TwoTable N r N) (x:Fin N) (S:Finset (Fin r)):=directResidualTrials T x S
def sample (U:TwoTable N r N):List (List Bool):=(directSampleTrials U).map fun t=>Bitmap.mask t.box.rows++Bitmap.mask t.box.last
def pivot (U:TwoTable N r N):List (List Bool):=(directPivotTrials U).reverse.map fun t=>Bitmap.mask t.box.rows++Bitmap.mask t.box.last
def single (U:TwoTable N r N) (x:Fin N):List (List Bool):=(directSingleTrials U x).reverse.map fun t=>Bitmap.mask t.box.rows++Bitmap.mask t.box.last
theorem queue_exact (T:TwoTable N r N) (x:Fin N) (S:Finset (Fin r)):
    single (relabelTwo T S) x++pivot (relabelTwo T S)++(sample (relabelTwo T S)).reverse=
      TrialList.sourceBoxes (order N) (ts T x S):=by
  unfold ts directResidualTrials directTrials TrialList.sourceBoxes sample pivot single
  simp only [List.map_reverse,List.reverse_append,List.map_append,List.map_map,Function.comp_def,source_payload,mapResidualTrial,List.append_assoc]
theorem source_round (side:Bool) (T:TwoTable N r N) (x:Fin N) (S:Finset (Fin r)) (hS:S.Nonempty)
    (current:TwoBox N N):
    let u:=width N r
    let w:=2*u+1
    let boxes:=TrialList.sourceBoxes (order N) (ts T x S)
    let requests:=Recount.sourceRequests (order N) (directIncidence T)
    let weights:=(order N).map (fun _=>1)
    let static:=TrialEvaluate.staticWords w 1 weights requests (Bitmap.mask S)
    let countRecords:=(ClearedRound.sourceRecords (order N) (fun _=>1) 1 S (ts T x S)).length-1
    ∃ best,bestTrial S (ts T x S)=some best ∧
      ∃ n≤1+DynamicRound.clock u (2*(order N).length+2*r+2) 1 (order N).length r boxes.length countRecords
        (Bitmap.mask S) weights requests+(2*w+3)+1,
        Ticks (TM2.step RoundFeedbackKernel.machine) n
          (RoundFeedbackKernel.cfg (some (.seed side)) none
            (DynamicLoop.owners side (DynamicRound.base (Recount.sourceRow (order N) current) [] (TrialList.queueWire boxes) static) []))
          (RoundFeedbackKernel.cfg none none (DynamicLoop.owners (!side) (DynamicRound.base
            (Recount.sourceRow (order N) (unionGridBox current best.box)) [] []
            (TrialEvaluate.staticWords w 1 weights requests (Bitmap.mask (S\best.marks)))) [])):=by
  intro u w boxes requests weights static countRecords
  have hR:r<2^u:= (show r≤u by simp [u,width];omega).trans_lt Nat.lt_two_pow_self
  have hD:1<2^u:=(show 1≤u by simp [u,width]).trans_lt Nat.lt_two_pow_self
  exact RoundFeedbackKernel.encoded_source_kernel side u (order N) (order_complete N) (order_nodup N)
    (fun _=>1) 1 (fun i:Fin 0=>Fin.elim0 i) 1 (by decide) unit_weight
    (solvedGrid T) (directIncidence T) (PivotAttemptCycle.incidence_exact T)
    current S (ts T x S) (residual_marks T x S)
    (fun t ht=>(residualTrial_sound T x S t ht).1)
    (fun t _=>num_fit S t) hR hD (fun t _=>den_fit S t) (residualTrial_fallback T x S hS)
end SharpSparseBases.Algorithm.Binary.TwoDirectFeedback
