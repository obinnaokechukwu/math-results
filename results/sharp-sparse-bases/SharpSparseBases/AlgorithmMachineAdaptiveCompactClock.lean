module
public import SharpSparseBases.AlgorithmMachineAdaptiveRoundClock
public import SharpSparseBases.AlgorithmMachineRawRationalRoundWidthFull
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open SharpSparseBases.Algorithm RawSmallSource RawAuxiliarySource RawArithmeticBudget
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def upperWidth (d S:ℕ):ℕ:=P_common (d+2) S+(2*(d+2)+4)*S+(d+2)+3
def paddedBound (d S:ℕ):ℕ:=(4*upperWidth d S+5)*S
def ambientBound (d S:ℕ):ℕ:=(S+1)^(2*(d+2))
def roundBound (d S:ℕ):ℕ:=
  let u:=upperWidth d S
  let A:=ambientBound d S
  let K:=(d+2)*A
  RoundFeedbackKernel.priceBound u (2*K+2*A+2) K A (paddedBound d S*((d+2)*A+2)) (K*(2*(2*u+1)+1)) (4*(A+1)^(d+5))
theorem bound_mono (u M K C I W B u' M' K' C' I' W' B':ℕ)
    (hu:u≤u') (hM:M≤M') (hK:K≤K') (hC:C≤C') (hI:I≤I') (hW:W≤W') (hB:B≤B'):
    RoundFeedbackKernel.priceBound u M K C I W B≤RoundFeedbackKernel.priceBound u' M' K' C' I' W' B':=by
  unfold RoundFeedbackKernel.priceBound DynamicRound.limit TrialList.limit TrialEvaluate.limit Round.roundClock BestScan.scanClock
    BestScan.oneStepClock CandidateBuild.totalClock CandidateBuild.clock CandidateBuild.zeroClock WeightScan.clock MaskCount.clock RecordEmit.clock
  gcongr
theorem compact_source_round_bound (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2)))
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let weights:=RawRationalCosts.values sizes fr
    let req:=reqs order (ThinScan.sourceRetained inc)
    RoundFeedbackKernel.sourceRoundBound (C:=C) (R:=R) (N:=N) u order weights req O.length≤roundBound d S:=by
  intro sizes qs S u O weights req
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hZ':∀i,(order i).length≤N:=fun i=>(order_length_card order ho hnd i).trans_le (hZ i)
  have hBounds:=AxisCompactWidth.small_guard_bound N sizes qs fr (by simpa [hLen] using hsmall)
    (axisSizes_le order hR hZ') (by simpa [hLen] using hCN)
  change N≤(AxisCompactWidth.augmentedSize N qs.length sizes qs fr)^(2*(d+2)) ∧ _ at hBounds
  rw [hLen] at hBounds
  obtain ⟨hN,_,_⟩:=hBounds
  change N≤S^(2*(d+2)) at hN
  have hA:N≤ambientBound d S:=hN.trans (Nat.pow_le_pow_left (by omega) _)
  have hwEq:u=RawPadding.chooseWidth (fun _=>P_common (d+2) S) N C sizes qs:=by simp [u,RawArithmeticBudget.weightedWidth,S,hLen]
  have hU:=RawPadding.chooseWidth_bound (fun _=>P_common (d+2) S) N C sizes qs
  rw [←hwEq] at hU
  have hS:RawPadding.compactSize N C sizes qs≤S:=by unfold S AxisCompactWidth.augmentedSize;omega
  have hu:u≤upperWidth d S:=by
    unfold upperWidth
    exact hU.trans (by have H:=Nat.mul_le_mul_left (2*(d+2)+4) hS;omega)
  have hFit:=RawPadding.chooseWidth_fit (fun _=>P_common (d+2) S) N C sizes qs (by omega)
  rw [←hwEq] at hFit
  have hRank:=sourceRanks order ho hR hZ' inc
  let w:=2*u+1
  let raw:=SparseExpand.encodeBinary w qs
  have he:(2:ℕ)^u≤2^w:=Nat.pow_le_pow_right (by decide) (by unfold w;omega)
  have hRankFit:(d+2)*N<2^w:=hFit.2.2.2.2.2.2.2.trans_le he
  have hfit:∀a∈qs,∀b∈a,∀j∈b,j<2^w:=fun a ha b hb j hj=>(hRank a ha b hb j hj).trans hRankFit
  have hd:SparseExpand.decodeRequests raw=qs:=SparseExpand.decodeBinary w qs hfit
  have hRankRaw:∀r∈raw,∀c∈r,∀b∈c,value b≤(d+2)*N:=by
    intro r hr c hc b hb
    obtain ⟨r',hr',rfl⟩:=List.mem_map.mp hr
    obtain ⟨c',hc',rfl⟩:=List.mem_map.mp hc
    obtain ⟨b',hb',rfl⟩:=List.mem_map.mp hb
    rw [value_bits (hfit r' hr' c' hc' b' hb')]
    exact (hRank r' hr' c' hc' b' hb').le
  have hWire:(SparseRepresentatives.inputWire raw).length≤paddedBound d S:=by
    have h:=RawPadding.wire_bound w qs
    have hs:(SparseRepresentatives.inputWire (RawPadding.compactRequests qs)).length≤S:=by unfold S AxisCompactWidth.augmentedSize RawPadding.compactSize;omega
    have hf:RawPadding.factor w≤4*upperWidth d S+5:=by unfold RawPadding.factor w;omega
    exact h.trans (Nat.mul_le_mul hf hs)
  have hRet:ThinScan.outputWire qs=Recount.recountWire req:=ThinScan.outputWire_source _ (canonical_complete order ho) inc
  have hI:(Recount.recountWire req).length≤paddedBound d S*((d+2)*ambientBound d S+2):=by
    have h:=SparseExpand.outputSize_bound raw ((d+2)*N) hRankRaw
    rw [hd] at h
    have hthin:=ThinScan.outputWire_length qs
    rw [hRet] at hthin
    exact (hthin.trans h).trans (Nat.mul_le_mul hWire (by gcongr))
  have hK:O.length≤(d+2)*ambientBound d S:=by
    rw [canonical_length]
    exact RawSmallPrep.size_sum_bound sizes _ (fun i=>(axisSizes_le order hR hZ' i).trans hA)
  have hWlen:weights.length=O.length:=by
    have H:=RawRationalGlobal.values_source (R:=R) (N:=N) order fr
    simpa [O,weights] using congrArg List.length H
  have hW:(WeightScan.rawWeights (2*u+1) weights).length≤(d+2)*ambientBound d S*(2*(2*upperWidth d S+1)+1):=by
    rw [WeightScan.rawWeights_length,hWlen]
    gcongr
  have hB:=sourceCandidateBound_polynomial R N C order (ambientBound d S) (hR.trans hA) hA (hCN.trans hA)
    (fun i=>(hZ' i).trans hA)
  unfold RoundFeedbackKernel.sourceRoundBound roundBound
  dsimp only
  exact bound_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu (by omega) hK (hCN.trans hA) hI hW hB
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
