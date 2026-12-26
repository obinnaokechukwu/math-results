module
public import SharpSparseBases.AlgorithmMachineRawSmallPrep
public import SharpSparseBases.AlgorithmMachineRawWidth
public import SharpSparseBases.AlgorithmMachineGreedyBoxSource
import Mathlib.Tactic

/-! Literal source-table specialization of physical raw entry. The label
order is the same contiguous row/middle/last ordering as the later box
and cost wire. Raw cells are the actual ordered source occurrences, not
an incidence oracle or a pre-thinned table. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawSmallSource
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

def axisSizes (R N:ℕ) (order:∀i,List (Z i)):Fin (d+2)→ℕ:=
  Fin.cases R (Fin.lastCases N fun i=>(order i).length)
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem axisSizes_list (R N:ℕ) (order:∀i,List (Z i)):
    List.ofFn (axisSizes R N order)=[R]++(List.ofFn fun i=>(order i).length)++[N]:=by
  rw [List.ofFn_succ]
  simp only [axisSizes,Fin.cases_zero,Fin.cases_succ]
  rw [List.ofFn_succ']
  simp
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem axisSizes_le (order:∀i,List (Z i)) (hR:R≤N) (hZ:∀i,(order i).length≤N):
    ∀ i,axisSizes R N order i≤N:=by
  intro i
  refine Fin.cases hR (fun j=>?_) i
  change Fin.lastCases N (fun i=>(order i).length) j≤N
  refine Fin.lastCases ?_ (fun k=>?_) j
  · simp
  · simpa using hZ k
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem canonical_complete (order:∀i,List (Z i)) (ho:∀i z,z∈order i):
    ∀ q:Recount.Label R N Z,q∈GreedyBox.canonicalOrder order:=by
  intro q
  cases q with
  | inl x=>simp [GreedyBox.canonicalOrder,List.mem_ofFn]
  | inr yz=>cases yz with
    | inl p=>
      obtain ⟨i,z⟩:=p
      simp only [GreedyBox.canonicalOrder,List.mem_append,List.mem_ofFn,List.mem_flatten]
      left;right
      refine ⟨(order i).map (fun z=>Sum.inr (Sum.inl ⟨i,z⟩)),⟨i,rfl⟩,?_⟩
      exact List.mem_map.mpr ⟨z,ho i z,rfl⟩
    | inr y=>simp [GreedyBox.canonicalOrder,List.mem_ofFn]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem canonical_length (order:∀i,List (Z i)):
    (GreedyBox.canonicalOrder (R:=R) (N:=N) order).length=(List.ofFn (axisSizes R N order)).sum:=by
  rw [axisSizes_list]
  simp [GreedyBox.canonicalOrder,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.add_comm]
theorem order_length_card (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hn:∀i,(order i).Nodup) (i:Fin d):
    (order i).length=Fintype.card (Z i):=by
  have he:(order i).toFinset=Finset.univ:=by ext x;simp [ho i x]
  rw [←List.toFinset_card_of_nodup (hn i),he,Finset.card_univ]
def sourceWidth (d N C:ℕ):ℕ:=max (RawWidth.width (d+2) N C) (Nat.log 2 ((d+2)*N)+1)
theorem rank_width (d N C:ℕ):(d+2)*N<2^(sourceWidth d N C):=
  (Nat.lt_pow_succ_log_self (b:=2) (by decide) _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

def sourceRaw (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)):List SparseExpand.Request:=
  SparseExpand.encodeBinary (sourceWidth d N C)
    (Recount.sourceRequests (GreedyBox.canonicalOrder order) inc)
omit [∀i,Fintype (Z i)] in
theorem sourceRaw_count (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)):
    (sourceRaw order inc).length=C:=by
  simp [sourceRaw,SparseExpand.encodeBinary,Recount.sourceRequests]
omit [∀i,Fintype (Z i)] in
theorem sourceRanks (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hR:R≤N) (hZ:∀i,(order i).length≤N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)):
    ∀ a∈Recount.sourceRequests (GreedyBox.canonicalOrder order) inc,∀ b∈a,∀ j∈b,j<(d+2)*N:=by
  intro a ha b hb j hj
  obtain ⟨c,rfl⟩:=List.mem_ofFn.mp ha
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp hb
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp hj
  have hl:=List.idxOf_lt_length_iff.mpr (canonical_complete (R:=R) (N:=N) order ho q)
  rw [canonical_length] at hl
  exact hl.trans_le (RawSmallPrep.size_sum_bound (axisSizes R N order) N (axisSizes_le order hR hZ))

theorem encoded_source_small (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
    (hR:R≤N) (hZcard:∀i,Fintype.card (Z i)≤N) (hN:2≤N) (hC:0<C) (hCN:C≤N)
    (hsmall:N≤C^(2*(d+2))) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)):
    let w:=sourceWidth d N C
    let sizes:=axisSizes R N order
    let raw:=sourceRaw order inc
    let S:=RawSmallPrep.size w N C sizes raw
    ∃ z:TapeCfg (RawSmallPrep.Alphabet (d+2)) (RawSmallPrep.Phase (d+2)) RawSmallPrep.Register,
      ∃ t≤RawSmallPrep.bitClock (d+2) S,∃ stk,
      TrCfg (⟨none,none,stk⟩:RawSmallPrep.Cfg (d+2)) z ∧
      Ticks (TM1.step (tr RawSmallPrep.machine)) t (packedTape S (RawSmallPrep.input w N C sizes raw)) z ∧
      stk (RawSmallPrep.weightSlot (.aux .word))=bits w (Algorithm.auxiliaryWeight (d+2) N C) ∧
      stk (RawSmallPrep.incidenceSlot (.expand .output))=
        Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder order) inc) ∧
      stk (RawSmallPrep.incidenceSlot (.thin .output))=
        Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder order) (ThinScan.sourceRetained inc)) ∧
      (∀ k,stk (RawSmallPrep.maskSlot k)=(InitialMasks.output sizes C).stk k):=by
  intro w sizes raw S
  have hZ:∀i,(order i).length≤N:=fun i=>(order_length_card order ho hoNodup i).trans_le (hZcard i)
  let req:=Recount.sourceRequests (GreedyBox.canonicalOrder order) inc
  have hwidth:RawWidth.width (d+2) N C≤w:=le_max_left _ _
  obtain ⟨hw,hn,hcm,hpow,hl,ha,hb⟩:=RawWidth.width_fit (d+2) N C (by omega)
  have hTransfer:(2:ℕ)^(RawWidth.width (d+2) N C)≤2^w:=Nat.pow_le_pow_right (by decide) hwidth
  have hRank:=sourceRanks order ho hR hZ inc
  have hFit:∀ a∈req,∀b∈a,∀j∈b,j<2^w:=fun a h b hb j hj=>(hRank a h b hb j hj).trans (rank_width d N C)
  have hd:SparseExpand.decodeRequests raw=req:=SparseExpand.decodeBinary w req hFit
  have hr:∀a∈SparseExpand.decodeRequests raw,∀b∈a,b.length=d+2:=by rw [hd];exact ThinScan.sourceRequests_width _ inc
  have hBound:∀a∈raw,∀b∈a,∀j∈b,value j≤(d+2)*N:=by
    intro a ha' b hb' j hj
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hb'
    obtain ⟨j0,hj0,rfl⟩:=List.mem_map.mp hj
    rw [value_bits (hFit a ha b hb j0 hj0)]
    exact (hRank a ha b hb j0 hj0).le
  have hc:raw.length=C:=sourceRaw_count order inc
  have H:=RawSmallPrep.encoded_small_bit_time w N (hw.trans_le hwidth) hN (hn.trans_le hTransfer) (hl.trans_le hTransfer)
    raw (by rw [hc];exact hC) (by rw [hc];exact hcm.trans_le hTransfer) (by rw [hc];exact hpow.trans_le hTransfer)
    (ha.trans_le hTransfer) (by rw [hc];exact hb.trans_le hTransfer) sizes (axisSizes_le order hR hZ)
    (by rw [hc];exact hCN) (by rw [hc];exact hsmall) hr hBound
  dsimp only at H
  rw [hc,hd,ThinScan.outputWire_source _ (canonical_complete order ho) inc] at H
  exact H

end SharpSparseBases.Algorithm.Binary.RawSmallSource
