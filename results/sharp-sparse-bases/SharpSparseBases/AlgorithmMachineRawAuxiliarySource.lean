module
public import SharpSparseBases.AlgorithmMachineRawAuxiliaryReady
public import SharpSparseBases.AlgorithmMachineRawPadding
public import SharpSparseBases.AlgorithmMachineRawSmallSource
import Mathlib.Tactic

/-! Source-specialized complete auxiliary raw preparation with an explicit
compact-size arithmetic-width budget. The initial ordinary execution
returns actual original/retained incidence, current box/residual/radix
owners and the complete physical fixed auxiliary cost state. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawAuxiliarySource
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open RawSmallSource

theorem smallPrice_size_mono (h w m:ℕ) {S T:ℕ} (hs:S≤T):
    RawAuxiliaryReady.smallPrice h S w m≤RawAuxiliaryReady.smallPrice h T w m:=by
  have h1:RawGuard.price S w h≤RawGuard.price T w h:=by unfold RawGuard.price;omega
  have h2:=RawSmallPrep.rawIncidence_poly_mono (K:=h*m^(2*h)) hs
  unfold RawAuxiliaryReady.smallPrice RawSmallPrep.smallPrice
  omega
theorem bitClock_mono (h:ℕ) {S T:ℕ} (hs:S≤T):
    RawAuxiliaryReady.bitClock h S≤RawAuxiliaryReady.bitClock h T:=by
  have h1:=RawAuxiliaryReady.smallPrice_mono (h:=h) (S:=S) hs hs
  have h2:=smallPrice_size_mono h T T hs
  have hp:=h1.trans h2
  dsimp [RawAuxiliaryReady.bitClock]
  gcongr

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

def reqs (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)):List Recount.Request:=
  Recount.sourceRequests (GreedyBox.canonicalOrder order) inc

theorem encoded_source_small (P:ℕ→ℕ) (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
    (hR:R≤N) (hZcard:∀i,Fintype.card (Z i)≤N) (hN:2≤N) (hC:0<C) (hCN:C≤N)
    (hsmall:N≤C^(2*(d+2))) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S0:=RawPadding.compactSize N C sizes qs
    let w:=RawPadding.chooseWidth P N C sizes qs
    let raw:=SparseExpand.encodeBinary w qs
    let S:=RawSmallPrep.size w N C sizes raw
    let bound:=(2*(P S0+(2*(d+2)+4)*S0+(d+2)+3)+3)*S0
    ∃ z:TapeCfg (RawAuxiliaryReady.Alphabet (d+2)) (RawAuxiliaryReady.Phase (d+2)) RawAuxiliaryReady.Register,
      ∃ t≤RawAuxiliaryReady.bitClock (d+2) bound,∃ stk,
      TrCfg (⟨none,none,stk⟩:RawAuxiliaryReady.Cfg (d+2)) z ∧
      Ticks (TM1.step (tr RawAuxiliaryReady.machine)) t (packedTape S (RawAuxiliaryReady.input w N C sizes raw)) z ∧
      stk (.raw (RawSmallPrep.incidenceSlot (.expand .output)))=Recount.recountWire qs ∧
      stk (.raw (RawSmallPrep.incidenceSlot (.thin .output)))=
        Recount.recountWire (reqs order (ThinScan.sourceRetained inc)) ∧
      (∀ k,stk (.raw (RawSmallPrep.maskSlot k))=(InitialMasks.output sizes C).stk k) ∧
      (∀ k,stk (RawAuxiliaryReady.costSlot k)=
        (AuxiliaryCostState.output sizes w (Algorithm.auxiliaryWeight (d+2) N C)).stk k):=by
  intro sizes qs S0 w raw S bound
  have hZ:∀i,(order i).length≤N:=fun i=>(order_length_card order ho hoNodup i).trans_le (hZcard i)
  obtain ⟨hw,hn,hcm,hpow,hl,ha,hb,hRankFit⟩:=RawPadding.chooseWidth_fit P N C sizes qs (by omega)
  have hRank:=sourceRanks order ho hR hZ inc
  have hFit:∀ a∈qs,∀b∈a,∀j∈b,j<2^w:=fun a h b hb j hj=>(hRank a h b hb j hj).trans hRankFit
  have hd:SparseExpand.decodeRequests raw=qs:=SparseExpand.decodeBinary w qs hFit
  have hr:∀a∈SparseExpand.decodeRequests raw,∀b∈a,b.length=d+2:=by rw [hd];exact ThinScan.sourceRequests_width _ inc
  have hBound:∀a∈raw,∀b∈a,∀j∈b,value j≤(d+2)*N:=by
    intro a ha' b hb' j hj
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hb'
    obtain ⟨j0,hj0,rfl⟩:=List.mem_map.mp hj
    rw [value_bits (hFit a ha b hb j0 hj0)]
    exact (hRank a ha b hb j0 hj0).le
  have hc:raw.length=C:=by simp [raw,qs,reqs,SparseExpand.encodeBinary,Recount.sourceRequests]
  have H:=RawAuxiliaryReady.encoded_small_bit_time w N hw hN hn hl raw
    (by rw [hc];exact hC) (by rw [hc];exact hcm) (by rw [hc];exact hpow) ha (by rw [hc];exact hb)
    sizes (axisSizes_le order hR hZ) (by rw [hc];exact hCN) (by rw [hc];exact hsmall) hr hBound
  dsimp only at H
  have hRet:ThinScan.outputWire qs=Recount.recountWire (reqs order (ThinScan.sourceRetained inc)):=
    ThinScan.outputWire_source _ (canonical_complete order ho) inc
  rw [hc,hd,hRet] at H
  obtain ⟨z,t,ht,stk,hrel,hRun,hO,hR',hM,hState⟩:=H
  have hPad:S≤bound:=RawPadding.chooseWidth_padding P N C sizes qs
  exact ⟨z,t,ht.trans (bitClock_mono (d+2) hPad),stk,hrel,hRun,hO,hR',hM,hState⟩

end SharpSparseBases.Algorithm.Binary.RawAuxiliarySource
