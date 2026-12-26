module
public import SharpSparseBases.AlgorithmMachineRawGlobalReady
public import SharpSparseBases.AlgorithmMachineRawArithmeticBudget
import Mathlib.Tactic

/-! Finite ordinary compiler and literal source polynomial for the
raw initial global-A state. No precomputed V/minimum/A or radix reset:
the exact charged RawGlobalReady machine is the only execution used. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace CapacityUnary
deriving instance Fintype for Phase
end CapacityUnary
namespace GlobalA
deriving instance Fintype for Phase
end GlobalA
namespace RawGlobalReady
noncomputable section
deriving instance Fintype for Phase
end
instance (d:ℕ):Inhabited (Phase d):=⟨.done false⟩
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm RawSmallSource RawAuxiliarySource

theorem stack_calls (p:Phase d):stackCalls (machine p)≤2*(d+2)+4:=by
  cases p with
  | ready q=>rw [machine,relocate_calls];exact RawAuxiliaryReady.stack_calls q
  | copy i q=>rw [machine,relocate_calls];exact (CopyWord.stack_calls q).trans (by omega)
  | global q=>rw [machine,relocate_calls];exact (GlobalA.stack_calls q).trans (by omega)
  | done b=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (@machine d)) S:=by
  have H:TM2.Supports (@machine d) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩

theorem input_bound (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (rs:List SparseRepresentatives.Request):
    Bounded (input w N m sizes rs).stk (RawSmallPrep.size w N m sizes rs):=by
  intro k
  cases k with
  | ready k=>exact RawAuxiliaryReady.input_bound w N m sizes rs k
  | _=>simp [input]

theorem copyPrice_le (r:Fin (d+1)→ℕ) (U:ℕ) (hU:∀i,r i≤U):
    copyPrice r 0≤(d+1)*(3*U+4):=by
  unfold copyPrice
  rw [List.drop_zero,List.map_ofFn]
  exact RawSmallPrep.size_sum_bound (fun i=>3*(r i-1)+4) _ (fun i=>by have h:=hU i;omega)

def explicitBound (d S:ℕ):ℕ:=S^(2*(d+2))
def retainedLengthBound (d S:ℕ):ℕ:=S*((d+2)*explicitBound d S+2)
def globalPartBound (d S:ℕ):ℕ:=
  let M:=explicitBound d S
  let V:=M^(d+1)
  let L:=retainedLengthBound d S
  V*((d+1)*(M+2)+3)+2+(2*L+S*(3*S+5)+2)+(V+1)*(3*S+5)+3

def polyPrice (d S:ℕ):ℕ:=
  RawAuxiliaryReady.smallPrice (d+2) S S S+(d+1)*(3*explicitBound d S+4)+globalPartBound d S+1

theorem globalPart_mono {d S T:ℕ} (hs:S≤T):globalPartBound d S≤globalPartBound d T:=by
  dsimp [globalPartBound,retainedLengthBound,explicitBound]
  gcongr

theorem polyPrice_mono {d S T:ℕ} (hs:S≤T):polyPrice d S≤polyPrice d T:=by
  have h1:=RawAuxiliaryReady.smallPrice_mono (h:=d+2) (S:=S) hs hs
  have h2:=RawAuxiliarySource.smallPrice_size_mono (d+2) T T hs
  have h3:=h1.trans h2
  have h4:(d+1)*(3*explicitBound d S+4)≤(d+1)*(3*explicitBound d T+4):=by unfold explicitBound;gcongr
  have h5:=globalPart_mono (d:=d) hs
  unfold polyPrice
  omega

def bitClock (d S:ℕ):ℕ:=
  let n:=polyPrice d S
  n*(1+(2*(d+2)+4)*(2*(S+(2*(d+2)+4)*n)+3))
theorem bitClock_mono {d S T:ℕ} (hs:S≤T):bitClock d S≤bitClock d T:=by
  have hp:=polyPrice_mono (d:=d) hs
  dsimp [bitClock]
  gcongr

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem source_price_bound (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
    (hR:R≤N) (hZcard:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hsmall:N≤C^(2*(d+2)))
    (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z))) (w:ℕ) (hRankFit:(d+2)*N<2^w):
    let sizes:=axisSizes R N order
    let r:=GlobalA.radices R Z
    let V:=sourceVolume (R:=R) (Z:=Z)
    let W:=Algorithm.auxiliaryWeight (d+2) N C
    let qs:=reqs order inc
    let ret:=reqs order (ThinScan.sourceRetained inc)
    let raw:=SparseExpand.encodeBinary w qs
    let S:=RawSmallPrep.size w N C sizes raw
    let m:=representativeMin (orderedThin inc)
    RawSmallPrep.smallClock w N C sizes raw+AuxiliaryCostState.price sizes w W+1+
      copyPrice r 0+GlobalA.globalClock (d+1) N V S m ret+1≤polyPrice d S:=by
  intro sizes r V W qs ret raw S m
  have hZ:∀i,(order i).length≤N:=fun i=>(order_length_card order ho hoNodup i).trans_le (hZcard i)
  have hSize:∀i,sizes i≤N:=axisSizes_le order hR hZ
  have hRank:=sourceRanks order ho hR hZ inc
  have hFit:∀ a∈qs,∀b∈a,∀j∈b,j<2^w:=fun a h b hb j hj=>(hRank a h b hb j hj).trans hRankFit
  have hd:SparseExpand.decodeRequests raw=qs:=SparseExpand.decodeBinary w qs hFit
  have hBound:∀a∈raw,∀b∈a,∀j∈b,value j≤(d+2)*N:=by
    intro a ha' b hb' j hj
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hb'
    obtain ⟨j0,hj0,rfl⟩:=List.mem_map.mp hj
    rw [value_bits (hFit a ha b hb j0 hj0)]
    exact (hRank a ha b hb j0 hj0).le
  have hc:raw.length=C:=by simp [raw,qs,reqs,SparseExpand.encodeBinary,Recount.sourceRequests]
  have hCS:C≤S:=by
    have H:=RawSmallPrep.request_count_le raw
    rw [hc] at H
    unfold S RawSmallPrep.size RawGuard.size;omega
  have hwS:w≤S:=RawSmallPrep.width_le_size w N C sizes raw
  have hN:N≤explicitBound d S:=hsmall.trans (Nat.pow_le_pow_left hCS _)
  have hRaw:=RawSmallPrep.small_clock_bound w N C sizes hSize hsmall raw hBound
  have hcst:=AuxiliaryCostState.price_bound sizes w W
  have hSum:=RawSmallPrep.size_sum_bound sizes (C^(2*(d+2))) (fun i=>(hSize i).trans hsmall)
  have hFrame:AuxiliaryCostState.size sizes w≤(d+2)*C^(2*(d+2))+w:=by unfold AuxiliaryCostState.size;omega
  have hCost:=hcst.trans (RawAuxiliaryReady.polyPrice_mono (d+2) hFrame)
  have hPrep:RawSmallPrep.smallClock w N C sizes raw+AuxiliaryCostState.price sizes w W+1≤
      RawAuxiliaryReady.smallPrice (d+2) S w C:=
    Nat.add_le_add_right (Nat.add_le_add hRaw hCost) 1
  have hPrep':=hPrep.trans (RawAuxiliaryReady.smallPrice_mono (h:=d+2) (S:=S) hwS hCS)
  have hrN:∀ i,r i≤N:=by
    intro i
    have he:r i=sizes (Fin.castSucc i):=radix_size_eq order ho hoNodup i
    rw [he]
    exact hSize _
  have hCopy:=copyPrice_le r (explicitBound d S) (fun i=>(hrN i).trans hN)
  have hV:V≤(explicitBound d S)^(d+1):=by
    have H:=GlobalA.capacity_polynomial r N hrN
    have E:(List.ofFn r).prod=V:=GlobalA.radices_product R Z
    rw [E] at H
    exact H.trans (Nat.pow_le_pow_left hN _)
  have hm:m≤S:=by
    obtain ⟨⟨c,hc⟩,_⟩:=representativeMin_spec (orderedThin inc) hC
    have H:=retained_count_bound order inc w c
    change (orderedThin inc c).card≤(SparseRepresentatives.inputWire raw).length at H
    have E:(orderedThin inc c).card=m:=hc
    rw [E] at H
    exact H.trans (by unfold S RawSmallPrep.size RawGuard.size;omega)
  have hRetLen:(Recount.recountWire ret).length≤retainedLengthBound d S:=by
    have H:=SparseExpand.outputSize_bound raw ((d+2)*N) hBound
    rw [hd] at H
    have hq:=ThinScan.outputWire_length qs
    have he:ThinScan.outputWire qs=Recount.recountWire ret:=ThinScan.outputWire_source _ (canonical_complete order ho) inc
    rw [he] at hq
    have hWire:(SparseRepresentatives.inputWire raw).length≤S:=by unfold S RawSmallPrep.size RawGuard.size;omega
    have hU:(d+2)*N+2≤(d+2)*explicitBound d S+2:=by gcongr
    exact (hq.trans H).trans (Nat.mul_le_mul hWire hU)
  have hRetCount:ret.length≤S:=by simpa [ret,reqs,Recount.sourceRequests] using hCS
  have hGlobal:GlobalA.globalClock (d+1) N V S m ret≤globalPartBound d S:=by
    unfold GlobalA.globalClock CapacityUnary.stageClock RepresentativeMin.clock RepresentativeMin.scanClock
    dsimp [globalPartBound]
    have h1:V*((d+1)*(N+2)+3)≤(explicitBound d S)^(d+1)*((d+1)*(explicitBound d S+2)+3):=by gcongr
    have h2:ret.length*(3*S+5)≤S*(3*S+5):=Nat.mul_le_mul_right _ hRetCount
    have h3:(V+1)*(3*m+5)≤((explicitBound d S)^(d+1)+1)*(3*S+5):=by gcongr
    omega
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hPrep' hCopy) hGlobal) 1

theorem encoded_source_one_tape (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
    (hR:R≤N) (hZcard:∀i,Fintype.card (Z i)≤N) (hN:2≤N) (hC:0<C) (hCN:C≤N)
    (hsmall:N≤C^(2*(d+2))) (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z)))
    (hnd:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
    (w:ℕ) (hw:0<w) (hn:N<2^w) (hl:Nat.log 2 N<2^w) (hcm:C<2^w)
    (hpow:C^(2*(d+2))<2^w) (ha:2*AuxiliaryWeightMachine.num (d+2) N<2^w)
    (hb:AuxiliaryWeightMachine.den (d+2) C<2^w) (hRankFit:(d+2)*N<2^w):
    let sizes:=axisSizes R N order
    let r:=GlobalA.radices R Z
    let V:=sourceVolume (R:=R) (Z:=Z)
    let W:=Algorithm.auxiliaryWeight (d+2) N C
    let qs:=reqs order inc
    let ret:=reqs order (ThinScan.sourceRetained inc)
    let raw:=SparseExpand.encodeBinary w qs
    let S:=RawSmallPrep.size w N C sizes raw
    let m:=representativeMin (orderedThin inc)
    ∃ z:TapeCfg (Alphabet d) (Phase d) Register,∃ t≤bitClock d S,∃ stk,
      TrCfg (⟨none,none,stk⟩:Cfg d) z ∧ Ticks (TM1.step (tr machine)) t (packedTape S (input w N C sizes raw)) z ∧
      stk (AKey d)=UnaryCeilDiv.tok (actualA V (orderedThin inc)) ∧
      stk (minKey d)=UnaryMin.tokens m ∧
      (∀ i,stk (radixKey i)=List.replicate (r i-1) false) ∧
      (∀ k,stk (.ready (.raw (RawSmallPrep.maskSlot k)))=(InitialMasks.output sizes C).stk k) ∧
      (∀ f,stk (trialSlot true f)=TrialEvaluate.staticWords w 1 (AuxiliaryCostWire.costs sizes W) ret (List.replicate C true) f) ∧
      (∀ f,stk (trialSlot false f)=TrialEvaluate.staticWords w 1 (AuxiliaryCostWire.costs sizes W) qs (List.replicate C true) f):=by
  intro sizes r V W qs ret raw S m
  obtain ⟨n,hn',s,hRun,hA,hM,hRad,hMasks,hStat,hOrig⟩:=encoded_source_small order ho hoNodup hR hZcard hN hC hCN
    hsmall inc hnd hE w hw hn hl hcm hpow ha hb hRankFit
  have hN':n≤polyPrice d S:=hn'.trans (source_price_bound order ho hoNodup hR hZcard hC hsmall inc w hRankFit)
  have hBound:=input_bound w N C sizes raw
  obtain ⟨z,t,ht,hrel,hT⟩:=translate_run machine hRun (packedTape_related _ _ hBound) _ (2*(d+2)+4) hBound stack_calls
  refine ⟨z,t,ht.trans ?_,s,hrel,hT,hA,hM,hRad,hMasks,hStat,hOrig⟩
  dsimp [bitClock]
  rw [Nat.mul_comm n (2*(d+2)+4)]
  gcongr

end RawGlobalReady
end SharpSparseBases.Algorithm.Binary
