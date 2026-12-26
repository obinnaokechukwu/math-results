module
public import SharpSparseBases.AlgorithmMachineRawRationalGlobalTape
public import SharpSparseBases.AlgorithmMachineRawRationalGlobalFull
import Mathlib.Tactic

/-! Literal compact-size common-width source theorem through actual
global A preparation. This is the complete raw initial physical state
for the later adaptive source controller, without a prepared count or
score oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawRationalGlobal
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source_round_width_full (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
    (hR:R≤N) (hZcard:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N)
    (hsmall:N≤C^(2*(d+2))) (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z)))
    (hnd:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
    (fr:Fin (d+2)→Fraction) (hnonneg:∀i,0≤(fr i).numerator):
    let sizes:=axisSizes R N order
    let r:=GlobalA.radices R Z
    let V:=sourceVolume (R:=R) (Z:=Z)
    let qs:=reqs order inc
    let ret:=reqs order (ThinScan.sourceRetained inc)
    let S0:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let P:=RawArithmeticBudget.P_common (d+2)
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let w:=2*u+1
    let raw:=SparseExpand.encodeBinary w qs
    let m:=representativeMin (orderedThin inc)
    let bound:=(4*(P S0+(2*(d+2)+4)*S0+(d+2)+3)+5)*S0
    ∃ t≤polyPrice d bound,∃ stk,
      Ticks (TM2.step machine) t (input w N C sizes fr raw) ⟨none,none,stk⟩ ∧
      stk (AKey d)=UnaryCeilDiv.tok (actualA V (orderedThin inc)) ∧
      stk (minKey d)=UnaryMin.tokens m ∧
      (∀ i,stk (radixKey i)=List.replicate (r i-1) false) ∧
      (∀ k,stk (.ready (.raw (RawRationalInput.maskSlot k)))=(InitialMasks.output sizes C).stk k) ∧
      (∀ f,stk (trialSlot true f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr) ret (List.replicate C true) f) ∧
      (∀ f,stk (trialSlot false f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr) qs (List.replicate C true) f) ∧
      (∀ k,stk (.ready (RawRationalReady.costSlot k))=(RawRationalCosts.output sizes fr w N).stk k):=by
  intro sizes r V qs ret S0 P u w raw m bound
  let S:=RawRationalReady.size w N C sizes fr raw
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hwEq:u=RawPadding.chooseWidth (fun _=>P S0) N C sizes qs:=by simp [u,RawArithmeticBudget.weightedWidth,S0,hLen,P]
  have H:=RawPadding.chooseWidth_fit (fun _=>P S0) N C sizes qs (by omega)
  rw [←hwEq] at H
  obtain ⟨hu,hn0,hcm0,hpow0,_,_,_,hRankFit0⟩:=H
  have hw:0<w:=by unfold w;omega
  have hle:u≤w:=by unfold w;omega
  have hExp:(2:ℕ)^u≤2^w:=Nat.pow_le_pow_right (by decide) hle
  have hn:=hn0.trans_le hExp
  have hcm:=hcm0.trans_le hExp
  have hpow:=hpow0.trans_le hExp
  have hRankFit:=hRankFit0.trans_le hExp
  obtain ⟨hD,hclear,hnum,hden⟩:=RawArithmeticBudget.weighted_source_fits N sizes qs fr
  obtain ⟨t,ht,stk,hRun,hA,hM,hRad,hMasks,hStat,hOrig,hCosts⟩:=
    encoded_source_small_full order ho hoNodup hR hZcard hC hCN hsmall inc hnd hE w hw hn hcm hpow hRankFit fr hnonneg (fun i=>(hnum i).trans_le hExp) (fun i=>(hden i).trans_le hExp) (fun i=>(hclear i).trans_le hExp) (hD.trans_le hExp)
  have hPad:S≤bound:=by
    unfold S
    rw [RawRationalReady.size_eq]
    have h1:=RawPadding.padded_size_bound w N C sizes qs
    have h2:=AxisCompactWidth.padded_cost_bound fr w
    have hsum:=Nat.add_le_add h1 h2
    rw [←Nat.mul_add] at hsum
    have hU:=RawPadding.chooseWidth_bound (fun _=>P S0) N C sizes qs
    rw [←hwEq] at hU
    have hS:RawPadding.compactSize N C sizes qs≤S0:=by unfold S0 AxisCompactWidth.augmentedSize;omega
    have hwidth:u≤P S0+(2*(d+2)+4)*S0+(d+2)+3:=hU.trans (by have H:=Nat.mul_le_mul_left (2*(d+2)+4) hS;omega)
    have hF:RawPadding.factor w≤4*(P S0+(2*(d+2)+4)*S0+(d+2)+3)+5:=by unfold RawPadding.factor w;omega
    exact hsum.trans (Nat.mul_le_mul_right S0 hF)
  have hp:=source_price_bound order ho hoNodup hR hZcard hC hsmall inc w hRankFit fr
  exact ⟨t,(ht.trans hp).trans (polyPrice_mono hPad),stk,hRun,hA,hM,hRad,hMasks,hStat,hOrig,hCosts⟩

end SharpSparseBases.Algorithm.Binary.RawRationalGlobal
