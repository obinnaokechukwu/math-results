module
public import SharpSparseBases.AlgorithmMachineRawRationalLarge
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] {X G:Type} [DecidableEq X]
theorem encoded_large_original_tm2 (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G)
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
    ∃t≤RawGuard.price (paddedBound d S) (paddedBound d S) (d+2)+4,∃stk,
      Ticks (TM2.step (machine save gen start)) t
          (cfg (some (.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))))) none
            (rawOwners (RawRationalGlobal.input w N C sizes fr raw).stk))
          (cfg none (some true) stk) ∧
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
  refine ⟨n+1,hPrice.trans (Nat.add_le_add_right hPrice' 4),z,hTotal,?_,?_,?_,?_,?_,?_⟩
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
