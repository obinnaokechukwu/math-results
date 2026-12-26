module
public import SharpSparseBases.AlgorithmMachineAdaptiveFamilyFinite
public import SharpSparseBases.AlgorithmMachineRawLargeSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawRationalGlobal
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
variable {d:ℕ}
def largeOwners (s:RawRationalInput.Bank (d+2)→List Bool):Bank d→List Bool
  | .ready (.raw k)=>s k
  | _=>[]
theorem encoded_large (w N m:ℕ) (hw:0<w) (hn:N<2^w) (hm:0<m) (hmb:m<2^w) (hpow:m^(2*(d+2))<2^w)
    (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction) (rs:List SparseRepresentatives.Request)
    (hlarge:m^(2*(d+2))<N):
    ∃n≤RawHeader.costFrom (RawRationalReady.headerFields w N m sizes fr) 0+1+(2*w+5)+1+
      SparseFallback.clock w (d+2) rs+4,∃s,
      Ticks (TM2.step machine) n (input w N m sizes fr rs) ⟨none,some true,largeOwners s⟩ ∧
      s (.guard (RawGuard.guardSlot (.reps .output)))=(SparseRepresentatives.output rs).stk .output ∧
      (∀j,(∀k,j≠RawRationalInput.Bank.guard k)→s j=[]):=by
  obtain ⟨n,hn',s,hr1,sOut,sFrame⟩:=RawRationalInput.encoded_large w N m hw hn hm hmb hpow
    (RawRationalReady.headerFields w N m sizes fr) (RawRationalReady.header_N w N m sizes fr)
    (RawRationalReady.header_m w N m sizes fr) rs hlarge
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (RawRationalReady.rawLayout d) RawRationalReady.Phase.raw (RawRationalReady.nextPhase d)
    RawRationalInput.machine RawRationalReady.machine (fun _=>rfl) hr1
    (b:=RawRationalReady.input w N m sizes fr rs)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have he:t=(fun k=>match k with | .raw j=>s j | .cost _=>[]):=by
    funext k;cases k with
    | raw k=>have H:=congrFun hp k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | cost k=>exact hf _ (by intro j e;cases e)
  rw [he] at ht
  let a:RawRationalReady.Bank d→List Bool:=fun k=>match k with | .raw j=>s j | .cost _=>[]
  have hstop:Ticks (TM2.step RawRationalReady.machine) 1
      (⟨some .done,some true,a⟩:RawRationalReady.Cfg d) ⟨none,some true,a⟩:=ticks_one rfl
  have hReady:=ticks_join ht hstop
  obtain ⟨z,hz,hP,hF⟩:=halt_to_next (readyLayout d) Phase.ready finishReady
    RawRationalReady.machine machine (fun _=>rfl) hReady (b:=input w N m sizes fr rs)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have he':z=largeOwners s:=by
    funext k;cases k with
    | ready k=>have H:=congrFun hP k;change List.map id _=_ at H;rw [List.map_id] at H;cases k <;> exact H
    | _=>exact hF _ (by intro j e;cases e)
  rw [he'] at hz
  have hstop':Ticks (TM2.step machine) 1 (⟨some (.done true),some true,largeOwners s⟩:Cfg d)
      ⟨none,some true,largeOwners s⟩:=ticks_one rfl
  exact ⟨_,by omega,s,ticks_join hz hstop',sOut,sFrame⟩

end SharpSparseBases.Algorithm.Binary.RawRationalGlobal

namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] {X G:Type} [DecidableEq X]
def largeClock (d S calls:ℕ):ℕ:=
  SingletonTape.ordinaryClock (paddedBound d S) (RawGuard.price (paddedBound d S) (paddedBound d S) (d+2)+4) (callBound d calls)
omit [∀i,Fintype (Z i)] in
theorem anyWidth_heads (order:∀i,List (Z i)) (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z))) (w:ℕ):
    SparseRepresentatives.reps (SparseExpand.encodeBinary w (reqs order inc))=
      (heads (List.ofFn inc)).map (encodedHead w order):=by
  have he:SparseExpand.encodeBinary w (reqs order inc)=(List.ofFn inc).map (fun s=>s.map (encodedHead w order)):=by
    simp [reqs,SparseExpand.encodeBinary,Recount.sourceRequests,List.map_ofFn,List.map_map,Function.comp_def]
    rfl
  rw [he,reps_map];rfl

theorem encoded_large_original_one_tape (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G)
    (calls:ℕ) (hCalls:∀side q,stackCalls (gen side q)≤calls)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hlarge:C^(2*(d+2))<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hE:∀c,inc c≠[])
    (fr:Fin (d+2)→Fraction) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hm:∀i,0≤costMid i) (hl:0≤costLast):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let w:=2*u+1
    let raw:=SparseExpand.encodeBinary w qs
    let B:=headsBox (List.ofFn inc)
    ∃t≤largeClock d S calls,∃stk,∃tape:TapeCfg (Alphabet d X) (Phase d G) Register,
      TrCfg (cfg none (some true) stk) tape ∧
      Ticks (TM1.step (tr (machine save gen start))) t
        (packedTape (paddedBound d S)
          (cfg (some (.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))))) none
            (rawOwners (RawRationalGlobal.input w N C sizes fr raw).stk))) tape ∧
      stk (.inl (.ready (.raw (.guard (RawGuard.guardSlot (.reps .output))))))=
        SparseRepresentatives.requestWire ((heads (List.ofFn inc)).map (encodedHead w order)) ∧
      (∀j,(∀k,j≠.inl (.ready (.raw (.guard k))))→stk j=[]) ∧
      (∀p∈heads (List.ofFn inc),(encodedHead w order p).map value=Recount.sourceCell (GreedyBox.canonicalOrder order) p) ∧
      individualRepresentatives (List.ofFn inc)=some B ∧
      (∀c,∃p∈inc c,p.1∈B.rows ∧ (∀i,p.2.1 i∈B.middle i) ∧ p.2.2∈B.last) ∧
      gridBoxCost costMid costLast B≤(C:ℚ)*(1+(∑i,costMid i)+costLast):=by
  intro sizes qs S u w raw B
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hwEq:u=RawPadding.chooseWidth (fun _=>P_common (d+2) S) N C sizes qs:=by simp [u,RawArithmeticBudget.weightedWidth,S,hLen]
  have hFit:=RawPadding.chooseWidth_fit (fun _=>P_common (d+2) S) N C sizes qs (by omega)
  rw [←hwEq] at hFit
  have hT:(2:ℕ)^u≤2^w:=Nat.pow_le_pow_right (by decide) (by unfold w;omega)
  obtain ⟨n,hn,s,hRun,hOut,hFrame⟩:=RawRationalGlobal.encoded_large w N C (by unfold w;omega)
    (hFit.2.1.trans_le hT) hC (hFit.2.2.1.trans_le hT) (hFit.2.2.2.1.trans_le hT) sizes fr raw hlarge
  let z:=rawOwners (X:=X) (RawRationalGlobal.largeOwners (d:=d) s)
  have hHost:=raw_lift save gen start (RawRationalGlobal.input w N C sizes fr raw)
    ⟨none,some true,RawRationalGlobal.largeOwners s⟩ n _ rfl rfl rfl hRun
  have hStop:Ticks (TM2.step (machine save gen start)) 1 (cfg (some .large) (some true) z) (cfg none (some true) z):=ticks_one rfl
  have hTotal:=ticks_join hHost hStop
  let L:=RawRationalReady.size w N C sizes fr raw
  have hPad:L≤paddedBound d S:=padded_source N C sizes qs fr hLen
  have hB:Bounded (rawOwners (X:=X) (RawRationalGlobal.input w N C sizes fr raw).stk) (paddedBound d S):=by
    intro k;cases k with
    | inl k=>exact (RawRationalGlobal.input_bound w N C sizes fr raw k).trans hPad
    | inr k=>exact Nat.zero_le _
  have hHeader:=RawHeader.header_cost (RawRationalReady.headerFields w N C sizes fr)
  have hPrice:n+1≤RawGuard.price L w (d+2)+4:=by
    unfold RawGuard.price SparseFallback.clock at *
    unfold L RawRationalReady.size RawGuard.size
    omega
  have hwL:w≤L:=RawRationalReady.width_le_size w N C sizes fr raw
  have hPrice':RawGuard.price L w (d+2)≤RawGuard.price (paddedBound d S) (paddedBound d S) (d+2):=by
    unfold RawGuard.price FixedPower.clock FixedPower.roundClock
    have hwS:=hwL.trans hPad
    gcongr
  obtain ⟨tape,t,ht,hr,hTrace⟩:=translate_run (machine save gen start) hTotal (packedTape_related _ _ hB) _
    (callBound d calls) hB (stack_calls save gen start calls hCalls)
  refine ⟨t,ht.trans ?_,z,tape,hr,hTrace,?_,?_,?_,?_,?_,?_⟩
  · unfold largeClock SingletonTape.ordinaryClock
    have hm:n+1≤RawGuard.price (paddedBound d S) (paddedBound d S) (d+2)+4:=hPrice.trans (Nat.add_le_add_right hPrice' 4)
    rw [Nat.mul_comm (n+1) (callBound d calls)]
    gcongr
  · change s (.guard (RawGuard.guardSlot (.reps .output)))=_
    rw [hOut]
    change SparseRepresentatives.requestWire (SparseRepresentatives.reps raw)=_
    rw [anyWidth_heads order inc w]
  · intro j hj;cases j with
    | inr j=>rfl
    | inl j=>cases j with
      | ready j=>cases j with
        | raw k=>exact hFrame k (fun i e=>hj i (by rw [e]))
        | cost k=>rfl
      | _=>rfl
  · intro p hp
    obtain ⟨r,hr,hpR⟩:=heads_mem (List.ofFn inc) p hp
    obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hr
    have hOrderLen:∀i,(order i).length≤N:=fun i=>(order_length_card order ho hnd i).trans_le (hZ i)
    have hRank:=sourceRanks order ho hR hOrderLen inc
    have hReq:(inc c).map (Recount.sourceCell (GreedyBox.canonicalOrder order)) ∈
      Recount.sourceRequests (GreedyBox.canonicalOrder order) inc:=List.mem_ofFn.mpr ⟨c,rfl⟩
    have hpCell:Recount.sourceCell (GreedyBox.canonicalOrder order) p∈(inc c).map (Recount.sourceCell (GreedyBox.canonicalOrder order)):=List.mem_map.mpr ⟨p,hpR,rfl⟩
    have hFit':∀ j∈Recount.sourceCell (GreedyBox.canonicalOrder order) p,j<2^w:=fun j hj=>
      (hRank _ hReq _ hpCell j hj).trans (hFit.2.2.2.2.2.2.2.trans_le hT)
    exact SparseExpand.decodeBinaryCell w _ hFit'
  all_goals
    have hss:∀r∈List.ofFn inc,r≠[]:=by intro r hr;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr;exact hE i
    have hBB:=headsBox_eq (List.ofFn inc) hss
    obtain ⟨B',hB',hcover,hcost⟩:=individualRepresentatives_correct (List.ofFn inc) hss costMid costLast hm hl
    have he:B'=B:=Option.some.inj (hB'.symm.trans hBB)
    subst B'
    first | exact hB' | (intro c;exact hcover _ (List.mem_ofFn.mpr ⟨c,rfl⟩)) | (simpa using hcost)
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
