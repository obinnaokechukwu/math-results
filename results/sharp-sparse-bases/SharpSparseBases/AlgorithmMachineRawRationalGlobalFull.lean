module
public import SharpSparseBases.AlgorithmMachineRawRationalGlobal
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawRationalGlobal
open Turing StackLinker ConditionalTM2
open LocalOdometer (initialState iterate)
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source_small_full (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
    (hR:R≤N) (hZcard:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N)
    (hsmall:N≤C^(2*(d+2))) (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z)))
    (hnd:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
    (w:ℕ) (hw:0<w) (hn:N<2^w) (hcm:C<2^w)
    (hpow:C^(2*(d+2))<2^w) (hRankFit:(d+2)*N<2^w)
    (fr:Fin (d+2)→Fraction) (hnonneg:∀i,0≤(fr i).numerator)
    (hnum:∀i,(fr i).numerator.toNat<2^w) (hden:∀i,(fr i).denominator<2^w)
    (hc:∀i,cleared fr i<2^w) (hD:common fr<2^w):
    let sizes:=axisSizes R N order
    let r:=GlobalA.radices R Z
    let V:=sourceVolume (R:=R) (Z:=Z)
    let qs:=reqs order inc
    let ret:=reqs order (ThinScan.sourceRetained inc)
    let raw:=SparseExpand.encodeBinary w qs
    let S:=RawGuard.size (RawRationalReady.headerFields w N C sizes fr) raw
    let m:=representativeMin (orderedThin inc)
    ∃ n≤RawRationalInput.smallClock w C sizes (RawRationalReady.headerFields w N C sizes fr) raw+RawRationalReady.costsPrice w sizes fr+1+
      copyPrice r 0+GlobalA.globalClock (d+1) N V S m ret+1,∃ z,
      Ticks (TM2.step machine) n (input w N C sizes fr raw) ⟨none,none,z⟩ ∧
      z (AKey d)=UnaryCeilDiv.tok (actualA V (orderedThin inc)) ∧
      z (minKey d)=UnaryMin.tokens m ∧
      (∀ i,z (radixKey i)=List.replicate (r i-1) false) ∧
      (∀ k,z (.ready (.raw (RawRationalInput.maskSlot k)))=(InitialMasks.output sizes C).stk k) ∧
      (∀ f,z (trialSlot true f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr) ret (List.replicate C true) f) ∧
      (∀ f,z (trialSlot false f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr) qs (List.replicate C true) f) ∧
      (∀ k,z (.ready (RawRationalReady.costSlot k))=(RawRationalCosts.output sizes fr w N).stk k):=by
  intro sizes r V qs ret raw S m
  have hZ:∀i,(order i).length≤N:=fun i=>(order_length_card order ho hoNodup i).trans_le (hZcard i)
  have hRank:=sourceRanks order ho hR hZ inc
  have hFit:∀ a∈qs,∀b∈a,∀j∈b,j<2^w:=fun a h b hb j hj=>(hRank a h b hb j hj).trans hRankFit
  have hd:SparseExpand.decodeRequests raw=qs:=SparseExpand.decodeBinary w qs hFit
  have hr:∀a∈SparseExpand.decodeRequests raw,∀b∈a,b.length=d+2:=by rw [hd];exact ThinScan.sourceRequests_width _ inc
  have hRet:ThinScan.outputWire qs=Recount.recountWire ret:=ThinScan.outputWire_source _ (canonical_complete order ho) inc
  obtain ⟨n,hn',s,hT,hO,hR',hM,hCState⟩:=RawRationalReady.encoded_small w N C hw hn hC hcm hpow
    sizes (axisSizes_le order hR hZ) hCN hsmall fr hnonneg hnum hden hc hD raw hr
  rw [hd] at hO hR'
  rw [hRet] at hR'
  obtain ⟨a,hA,ap,af⟩:=halt_to_next (readyLayout d) Phase.ready finishReady RawRationalReady.machine machine (fun _=>rfl) hT
    (b:=input w N C sizes fr raw) (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have aEq (k:RawRationalReady.Bank d):a (.ready k)=s k:=by
    have h:=congrFun ap k;change List.map id _=_ at h;rw [List.map_id] at h;exact h
  have hrS:∀i,r i=sizes (Fin.castSucc i):=RawGlobalReady.radix_size_eq order ho hoNodup
  have aRad:∀ i,a (radixKey i)=List.replicate (r i-1) false:=by
    intro i
    have H: a (radixKey i)=List.replicate (sizes (Fin.castSucc i)-1) false:=
      (aEq _).trans (hM (.radix (Fin.castSucc i)))
    rw [←hrS i] at H
    exact H
  have aFresh:∀ k:GlobalA.Bank (d+1),a (.global k)=[]:=fun k=>af _ (fun j e=>by cases e)
  have aSave:a .saved=[]:=af _ (fun j e=>by cases e)
  have aRev:a .rev=[]:=af _ (fun j e=>by cases e)
  have hBRun:=copyAll r a aRad (fun i=>aFresh _) aSave aRev
  let b:=loaded r a (d+1)
  have bRaw:∀ k:RawRationalReady.Bank d,b (.ready k)=a (.ready k):=fun _=>rfl
  have bRet:b (retainedKey d)=Recount.recountWire ret:=
    (bRaw _).trans ((aEq _).trans hR')
  have hrpos:∀i,0<r i:=RawGlobalReady.source_radices_pos r (fun _=>rfl) inc hC hE
  have hrN:∀i,r i≤N:=by
    intro i
    rw [hrS i]
    exact axisSizes_le order hR hZ _
  have hB:∀c,(orderedThin inc c).card≤S:=by
    intro c
    have hb:=RawGlobalReady.retained_count_bound order inc w c
    change (orderedThin inc c).card≤(SparseRepresentatives.inputWire raw).length at hb
    exact hb.trans (by unfold S RawGuard.size;omega)
  have hm:0<m:=RawGlobalReady.actual_min_pos inc hC hE
  have hGlobal:∀ k,b (globalSlot k)=
      (GlobalA.cfg (some (.cap .push)) none (initialState r) 0 (Recount.recountWire ret) 0 0).stk k:=by
    intro k
    cases k with
    | cap k=>cases k with
      | axis k=>cases k with
        | hi i=>simp [b,globalSlot,loaded,GlobalA.cfg,GlobalA.owners,CapacityUnary.owners,LocalOdometer.owners,initialState,i.isLt]
        | lo i=>exact aFresh _
      | count=>exact aFresh _
    | «calc» k=>cases k with
      | min k=>cases k with
        | wire=>exact bRet
        | _=>exact aFresh _
      | div k=>cases k <;> exact aFresh _
  obtain ⟨t,ht,z,hz,hzP,hzF⟩:=globalRun r hrpos N hrN (GreedyBox.canonicalOrder order) inc hnd S hB hm b hGlobal
  have hV:(List.ofFn r).prod=V:=GlobalA.radices_product R Z
  simp only [hV] at ht hzP
  have hlast:Ticks (TM2.step machine) 1 (⟨some (.done false),none,z⟩:Cfg d) ⟨none,none,z⟩:=ticks_one rfl
  have zA:z (AKey d)=UnaryCeilDiv.tok (actualA V (orderedThin inc)):=hzP (.calc (.div .out))
  have zMin:z (minKey d)=UnaryMin.tokens m:=hzP (.calc (.min .least))
  have zFrame:(∀ k:RawRationalReady.Bank d,k≠RawRationalReady.Bank.raw (RawRationalInput.incidenceSlot (.thin .output))→z (.ready k)=s k):=by
    intro k hk
    have hh:=hzF (.ready k) (fun j e=>by
      cases j with
      | cap j=>cases e
      | «calc» j=>cases j with
        | min j=>cases j <;> first | exact hk (Bank.ready.inj e) | cases e
        | div j=>cases e)
    exact hh.trans ((bRaw _).trans (aEq _))
  have zMask:∀ k,z (.ready (.raw (RawRationalInput.maskSlot k)))=(InitialMasks.output sizes C).stk k:=by
    intro k
    exact (zFrame _ (by intro e;cases k <;> cases e)).trans (hM k)
  have zCosts:∀ k,z (.ready (RawRationalReady.costSlot k))=(RawRationalCosts.output sizes fr w N).stk k:=by
    intro k
    exact (zFrame _ (by intro e;cases k <;> cases e)).trans (hCState k)
  have zRet:z (retainedKey d)=Recount.recountWire ret:=hzP (.calc (.min .wire))
  have zOrig:z (originalKey d)=Recount.recountWire qs:=(zFrame _ (by intro e;cases e)).trans hO
  have zStatic:∀ (retain:Bool) f,z (trialSlot retain f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr)
      (if retain then ret else qs) (List.replicate C true) f:=by
    intro retain f
    cases f with
    | incidence=>cases retain <;> first | exact zRet | exact zOrig
    | weights=>exact zCosts .weights
    | D=>exact zCosts .D
    | residual=>exact zMask .residual
    | zeroNum=>exact zCosts .zeroNum
    | zeroCount=>exact zCosts .zeroCount
  have hTotal:=Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hn' (copyPrice r 0)) ht) 1
  refine ⟨n+copyPrice r 0+t+1,hTotal,z,ticks_join (ticks_join (ticks_join hA hBRun) hz) hlast,zA,zMin,?_,zMask,?_,?_,zCosts⟩
  · intro i
    have H:=zMask (.radix (Fin.castSucc i))
    change z (radixKey i)=List.replicate (sizes (Fin.castSucc i)-1) false at H
    rw [←hrS i] at H
    exact H
  · exact zStatic true
  · exact zStatic false

end SharpSparseBases.Algorithm.Binary.RawRationalGlobal
