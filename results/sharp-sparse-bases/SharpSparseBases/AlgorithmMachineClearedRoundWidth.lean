module
public import SharpSparseBases.AlgorithmMachineClearedRound
public import SharpSparseBases.AlgorithmMachineRawArithmeticBudget
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClearedRound
open SharpSparseBases.Algorithm RawArithmeticBudget AxisClearedWeights RawSmallSource RawAuxiliarySource
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem dot_le_sum (mask:List Bool) (weights:List ℕ):WeightScan.dot mask weights≤weights.sum:=by
  induction mask generalizing weights with
  | nil=>simp [WeightScan.dot]
  | cons x xs ih=>
    cases weights with
    | nil=>simp [WeightScan.dot]
    | cons y ys=>
      have H:=ih ys
      cases x <;> simp [WeightScan.dot,WeightScan.term] at H ⊢ <;> omega
theorem actual_record_fits (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2)))
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z)):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let a:=sourceRecord (GreedyBox.canonicalOrder order) (axisWeight fr) (common fr) remaining t
    a.num<2^u ∧ a.den<2^u ∧ C<2^u ∧ common fr<2^u:=by
  intro sizes qs u a
  let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hZ':∀i,(order i).length≤N:=fun i=>(order_length_card order ho hnd i).trans_le (hZ i)
  have hBounds:=AxisCompactWidth.small_guard_bound N sizes qs fr (by simpa [hLen] using hsmall)
    (axisSizes_le order hR hZ') (by simpa [hLen] using hCN)
  change N≤(AxisCompactWidth.augmentedSize N qs.length sizes qs fr)^(2*(d+2)) ∧ _ at hBounds
  rw [hLen] at hBounds
  obtain ⟨hN,hC,hS⟩:=hBounds
  change N≤S^(2*(d+2)) at hN
  change C≤S^(2*(d+2)) at hC
  have hNX:N≤X (d+2) S:=hN.trans (Nat.pow_le_pow_left (by omega) _)
  have hCX:C≤X (d+2) S:=hC.trans (Nat.pow_le_pow_left (by omega) _)
  have hSize:∀i,sizes i≤X (d+2) S:=fun i=>(axisSizes_le order hR hZ' i).trans hNX
  obtain ⟨hD,hW,_,_⟩:=AxisCompactWidth.source_fits N C sizes qs fr
  change common fr<2^AxisSelectedWeight.sourceWidth d S at hD
  change ∀i,cleared fr i<2^AxisSelectedWeight.sourceWidth d S at hW
  let weights:List ℕ:=(GreedyBox.canonicalOrder (R:=R) (N:=N) order).map (axisWeight fr)
  have hL:weights.length≤(d+2)*X (d+2) S:=by
    have he:weights.length=(List.ofFn sizes).sum:=by simp [weights,canonical_length,sizes]
    rw [he]
    exact RawSmallPrep.size_sum_bound sizes _ hSize
  have hW':∀v∈weights,v<2^AxisSelectedWeight.sourceWidth d S:=by
    intro v hv
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hv
    exact hW (axisOf q)
  have hsum:=cleared_box_sum_fit d S weights hL hW'
  have hn:a.num≤weights.sum:=dot_le_sum _ _
  have hA:AxisSelectedWeight.sourceWidth d S≤baseBudget (d+2) S:=by
    unfold baseBudget pivotBudget AxisCompactWidth.pivotWidth
    simp only [Nat.add_sub_cancel]
    omega
  have hDb:common fr<2^baseBudget (d+2) S:=hD.trans_le (Nat.pow_le_pow_right (by decide) hA)
  have hmark:(newlyServed remaining t).card≤C:=by simpa using Finset.card_le_univ (s:=newlyServed remaining t)
  have hm:=covered_count_fit (d+2) S _ (by omega) (hmark.trans hCX)
  have hden:a.den<2^P_common (d+2) S:=product_fit _ _ _ _ hDb hm
  have hCb:=covered_count_fit (d+2) S C (by omega) hCX
  have hu:= (weighted_components N sizes qs fr).2.2.2.2
  change P_common (d+2) (AxisCompactWidth.augmentedSize N qs.length sizes qs fr)≤u at hu
  rw [hLen] at hu
  have hbase:baseBudget (d+2) S≤u:=(base_le _ _).trans hu
  have hPow:(2:ℕ)^baseBudget (d+2) S≤2^u:=Nat.pow_le_pow_right (by decide) hbase
  exact ⟨(hn.trans_lt hsum).trans_le hPow,hden.trans_le (Nat.pow_le_pow_right (by decide) hu),hCb.trans_le hPow,hDb.trans_le hPow⟩
end SharpSparseBases.Algorithm.Binary.ClearedRound
