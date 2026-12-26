module
public import SharpSparseBases.AlgorithmMachineRawGlobalTape
import Mathlib.Tactic

/-! Literal compact-size common-width source theorem through actual
global A preparation. This is the complete raw initial physical state
for the later adaptive source controller, without a prepared count or
score oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawGlobalReady
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm RawSmallSource RawAuxiliarySource

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source_global_common (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
    (hR:R≤N) (hZcard:∀i,Fintype.card (Z i)≤N) (hN:2≤N) (hC:0<C) (hCN:C≤N)
    (hsmall:N≤C^(2*(d+2))) (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z)))
    (hnd:∀c,(inc c).Nodup) (hE:∀c,inc c≠[]):
    let sizes:=axisSizes R N order
    let r:=GlobalA.radices R Z
    let V:=sourceVolume (R:=R) (Z:=Z)
    let W:=Algorithm.auxiliaryWeight (d+2) N C
    let qs:=reqs order inc
    let ret:=reqs order (ThinScan.sourceRetained inc)
    let S0:=RawPadding.compactSize N C sizes qs
    let P:=RawArithmeticBudget.P_common (d+2)
    let w:=RawPadding.chooseWidth P N C sizes qs
    let raw:=SparseExpand.encodeBinary w qs
    let S:=RawSmallPrep.size w N C sizes raw
    let m:=representativeMin (orderedThin inc)
    let bound:=(2*(P S0+(2*(d+2)+4)*S0+(d+2)+3)+3)*S0
    ∃ z:TapeCfg (Alphabet d) (Phase d) Register,∃ t≤bitClock d bound,∃ stk,
      TrCfg (⟨none,none,stk⟩:Cfg d) z ∧ Ticks (TM1.step (tr machine)) t (packedTape S (input w N C sizes raw)) z ∧
      stk (AKey d)=UnaryCeilDiv.tok (actualA V (orderedThin inc)) ∧
      stk (minKey d)=UnaryMin.tokens m ∧
      (∀ i,stk (radixKey i)=List.replicate (r i-1) false) ∧
      (∀ k,stk (.ready (.raw (RawSmallPrep.maskSlot k)))=(InitialMasks.output sizes C).stk k) ∧
      (∀ f,stk (trialSlot true f)=TrialEvaluate.staticWords w 1 (AuxiliaryCostWire.costs sizes W) ret (List.replicate C true) f) ∧
      (∀ f,stk (trialSlot false f)=TrialEvaluate.staticWords w 1 (AuxiliaryCostWire.costs sizes W) qs (List.replicate C true) f):=by
  intro sizes r V W qs ret S0 P w raw S m bound
  obtain ⟨hw,hn,hcm,hpow,hl,ha,hb,hRankFit⟩:=RawPadding.chooseWidth_fit P N C sizes qs (by omega)
  obtain ⟨z,t,ht,stk,hrel,hRun,hA,hM,hRad,hMasks,hStat,hOrig⟩:=
    encoded_source_one_tape order ho hoNodup hR hZcard hN hC hCN hsmall inc hnd hE w hw hn hl hcm hpow ha hb hRankFit
  have hPad:S≤bound:=RawPadding.chooseWidth_padding P N C sizes qs
  exact ⟨z,t,ht.trans (bitClock_mono hPad),stk,hrel,hRun,hA,hM,hRad,hMasks,hStat,hOrig⟩

end SharpSparseBases.Algorithm.Binary.RawGlobalReady
