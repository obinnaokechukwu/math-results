module
public import SharpSparseBases.AlgorithmMachineRawRationalTape
public import SharpSparseBases.AlgorithmMachineRawArithmeticBudget
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawRationalReady
open SharpSparseBases.Algorithm AxisClearedWeights
open Turing StackLinker Turing.TM2to1 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open ConditionalTM2 (Ticks)
open RawArithmeticBudget RawSmallSource RawAuxiliarySource
variable {d:ℕ}
theorem header_length (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (i:Fin (3*(h d)+2)):
    (headerFields w N m sizes fr i).length=w:=by
  unfold headerFields
  split <;> try simp [bits_length]
  split <;> try simp [bits_length]
  split <;> try simp [bits_length]
  split <;> simp [bits_length]
theorem wire_uniform_length {K:ℕ} (fields:Fin K→List Bool) (w:ℕ) (hf:∀i,(fields i).length=w):
    (RawHeader.wireFrom fields 0).length=K*(2*w+1):=by
  have H (L:List (List Bool)) (hL:∀a∈L,a.length=w):
      (L.flatMap FieldParse.wire).length=L.length*(2*w+1):=by
    induction L with
    | nil=>simp
    | cons a as ih=>
      have ha:=hL a (by simp)
      have hs:=ih (fun a ha=>hL a (by simp [ha]))
      simp [List.flatMap_cons,hs,FieldParse.wire,ha,Nat.add_mul];omega
  unfold RawHeader.wireFrom RawHeader.pending
  rw [List.drop_zero,H]
  · simp
  · intro a ha;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha;exact hf _
theorem size_eq (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (rs:List SparseExpand.Request):
    size w N m sizes fr rs=RawSmallPrep.size w N m sizes rs+
      (((AxisCompactWidth.rawNumbers fr).map (bits w)).flatMap FieldParse.wire).length:=by
  have H (L:List ℕ):((L.map (bits w)).flatMap FieldParse.wire).length=L.length*(2*w+1):=by
    induction L with
    | nil=>simp
    | cons a as ih=>simp [List.flatMap_cons,FieldParse.wire,bits_length,ih,Nat.add_mul];omega
  unfold size RawSmallPrep.size RawGuard.size
  rw [wire_uniform_length _ w (header_length w N m sizes fr),wire_uniform_length _ w]
  · rw [H];simp [AxisCompactWidth.rawNumbers,h,Nat.add_mul];ring
  · intro i;rw [RawPadding.paddedHeader_eq];exact bits_length _ _
theorem polyPrice_mono (d:ℕ) {S T:ℕ} (hs:S≤T):polyPrice d S≤polyPrice d T:=by
  unfold polyPrice rawPrice costBound RawGuard.price FixedPower.clock FixedPower.roundClock GuardedExpand.guardedPrice GuardedExpand.price
    RawIncidencePrep.polynomial SparseExpand.polynomial ThinScan.polynomial ThinScan.candidateLimit AxisClearLoop.axisPrice
  dsimp only
  gcongr
theorem bitClock_mono (d:ℕ) {S T:ℕ} (hs:S≤T):bitClock d S≤bitClock d T:=by
  have hp:=polyPrice_mono d hs
  dsimp [bitClock]
  gcongr

theorem encoded_source_common {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (_hN:2≤N) (hC:0<C) (hCN:C≤N)
    (hsmall:N≤C^(2*(d+2))) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (fr:Fin (d+2)→Fraction) (hnonneg:∀i,0≤(fr i).numerator):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let ret:=reqs order (ThinScan.sourceRetained inc)
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let w:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let raw:=SparseExpand.encodeBinary w qs
    let B:=(2*(P_common (d+2) S+(2*(d+2)+4)*S+(d+2)+3)+3)*S
    ∃ z:TapeCfg (Alphabet d) (Phase d) Register,∃ t≤bitClock d B,∃ s,
      TrCfg (⟨none,none,s⟩:Cfg d) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (size w N C sizes fr raw) (input w N C sizes fr raw)) z ∧
      (∀ f,s (trialSlot true f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr) ret (List.replicate C true) f) ∧
      (∀ f,s (trialSlot false f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr) qs (List.replicate C true) f):=by
  intro sizes qs ret S w raw B
  have hZ':∀i,(order i).length≤N:=fun i=>(order_length_card order ho hoNodup i).trans_le (hZ i)
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hRawLen:raw.length=C:=by simp [raw,SparseExpand.encodeBinary,hLen]
  have hFit:=RawPadding.chooseWidth_fit (fun _=>P_common (d+2) S) N C sizes qs (by omega)
  have hwEq:w=RawPadding.chooseWidth (fun _=>P_common (d+2) S) N C sizes qs:=by simp [w,RawArithmeticBudget.weightedWidth,S,hLen]
  rw [←hwEq] at hFit
  obtain ⟨hw,hn,hcm,hpow,_,_,_,hRankFit⟩:=hFit
  obtain ⟨hD,hclear,hnum,hden⟩:=RawArithmeticBudget.weighted_source_fits N sizes qs fr
  have hRank:=sourceRanks order ho hR hZ' inc
  have hfit:∀a∈qs,∀b∈a,∀j∈b,j<2^w:=fun a ha b hb j hj=>(hRank a ha b hb j hj).trans hRankFit
  have hd:SparseExpand.decodeRequests raw=qs:=SparseExpand.decodeBinary w qs hfit
  have hr:∀a∈SparseExpand.decodeRequests raw,∀b∈a,b.length=d+2:=by rw [hd];exact ThinScan.sourceRequests_width _ inc
  have hrank:∀r∈raw,∀c∈r,∀b∈c,value b≤(d+2)*N:=by
    intro r hr c hc b hb
    obtain ⟨r',hr',rfl⟩:=List.mem_map.mp hr
    obtain ⟨c',hc',rfl⟩:=List.mem_map.mp hc
    obtain ⟨b',hb',rfl⟩:=List.mem_map.mp hb
    rw [value_bits (hfit r' hr' c' hc' b' hb')]
    exact (hRank r' hr' c' hc' b' hb').le
  have hRet:ThinScan.outputWire qs=Recount.recountWire ret:=ThinScan.outputWire_source _ (canonical_complete order ho) inc
  have hExec:=encoded_small_bit_time w N hw hn sizes (axisSizes_le order hR hZ') fr hnonneg hnum hden hclear hD raw
  rw [hRawLen] at hExec
  obtain ⟨z,t,ht,s,hrel,hT,hO,hRet',hM,hCost⟩:=hExec hC hcm hpow hCN hsmall hr hrank
  have hPad:size w N C sizes fr raw≤B:=by
    rw [size_eq]
    have H:=RawArithmeticBudget.weighted_padding_bound N sizes qs fr
    simpa [hLen,S,w,raw,B] using H
  have hViews:=static_views w N C sizes fr raw s hO hRet' hM hCost
  rw [hd,hRet] at hViews
  refine ⟨z,t,ht.trans (bitClock_mono d hPad),s,hrel,hT,?_,hViews.1⟩
  intro f;cases f <;> exact hViews.2 _
end SharpSparseBases.Algorithm.Binary.RawRationalReady
