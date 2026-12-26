module
public import SharpSparseBases.AlgorithmMachineRawRationalReady
public import SharpSparseBases.AlgorithmMachineRawGlobalReady
public import SharpSparseBases.AlgorithmMachineRawAuxiliarySource
public import SharpSparseBases.AlgorithmMachineGlobalA
public import SharpSparseBases.AlgorithmMachineTrialEvaluate
public import SharpSparseBases.AlgorithmSourceProgram
import Mathlib.Tactic

/-! Actual initial A from the raw arbitrary-rational prepared state. Each original
row/middle radix tail is paid-forward-copied into a distinct GlobalA
odometer owner, preserving original physical radix for later rounds.
The retained incidence owner supplies the actual minimum. Original
incidence and all costs/masks remain framed. No odometer reset assumed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawRationalGlobal
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open LocalOdometer (initialState iterate)
inductive Bank (d:ℕ) | ready (k:RawRationalReady.Bank d) | global (k:GlobalA.Bank (d+1)) | saved | rev
deriving DecidableEq,Repr,Fintype
inductive Phase (d:ℕ) | ready (q:RawRationalReady.Phase d) | copy (i:Fin (d+1)) (q:CopyWord.Phase) |
  global (q:GlobalA.Phase (d+1)) | done (large:Bool)
deriving DecidableEq,Repr
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Register
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Register
variable {d:ℕ}
def radixKey (i:Fin (d+1)):Bank d:=.ready (.raw (RawRationalInput.maskSlot (.radix (Fin.castSucc i))))
def duplicateKey (i:Fin (d+1)):Bank d:=.global (.cap (.axis (.hi i)))
def retainedKey (d:ℕ):Bank d:=.ready (.raw (RawRationalInput.incidenceSlot (.thin .output)))
def originalKey (d:ℕ):Bank d:=.ready (.raw (RawRationalInput.incidenceSlot (.expand .output)))
def AKey (d:ℕ):Bank d:=.global (.calc (.div .out))
def minKey (d:ℕ):Bank d:=.global (.calc (.min .least))
def readyLayout (d:ℕ):Layout (RawRationalReady.Alphabet d) (Alphabet d):=
  ⟨⟨Bank.ready,fun _ _ e=>Bank.ready.inj e⟩,fun _=>Equiv.refl Bool⟩
def copySlot (i:Fin (d+1)):CopyWord.Bank→Bank d
  | .source=>radixKey i | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>duplicateKey i
def copyLayout (i:Fin (d+1)):Layout CopyWord.Alphabet (Alphabet d):=
  ⟨⟨copySlot i,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def globalSlot :GlobalA.Bank (d+1)→Bank d
  | .calc (.min .wire)=>retainedKey d
  | k=>.global k
def globalBack :Bank d→GlobalA.Bank (d+1)
  | .global k=>k | _=>.calc (.min .wire)
theorem global_inverse :Function.LeftInverse (globalBack (d:=d)) globalSlot:=by
  intro k
  cases k with
  | cap k=>rfl
  | «calc» k=>cases k with
    | min k=>cases k <;> rfl
    | div k=>rfl
def globalLayout (d:ℕ):Layout (@GlobalA.Alphabet (d+1)) (Alphabet d):=
  ⟨⟨globalSlot,global_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def phaseAt (d n:ℕ):Phase d:=if hn:n<d+1 then .copy ⟨n,hn⟩ (.read false) else .global (.cap .push)
def finishReady (r:Register):Phase d:=if r.getD false then .done true else phaseAt d 0
def machine :Phase d→Stmt d
  | .ready q=>relocate (readyLayout d) Phase.ready finishReady (RawRationalReady.machine q)
  | .copy i q=>relocate (copyLayout i) (Phase.copy i) (fun _=>phaseAt d (i.val+1)) (CopyWord.machine q)
  | .global q=>relocate (globalLayout d) Phase.global (fun _=>.done false) (GlobalA.machine q)
  | .done _=>.halt

def input (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→SharpSparseBases.Algorithm.Fraction) (rs:List SparseRepresentatives.Request):Cfg d:=
  ⟨some (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))),none,fun
    | .ready k=>(RawRationalReady.input w N m sizes fr rs).stk k | _=>[]⟩

theorem duplicateKey_inj:Function.Injective (duplicateKey (d:=d)):=by
  intro a b e
  exact LocalOdometer.Bank.hi.inj (CapacityUnary.Bank.axis.inj (GlobalA.Bank.cap.inj (Bank.global.inj e)))
theorem copyStep (i:Fin (d+1)) (s:Bank d→List Bool) (word:List Bool)
    (hSource:s (radixKey i)=word) (hDest:s (duplicateKey i)=[]) (hSave:s .saved=[]) (hRev:s .rev=[]):
    Ticks (TM2.step machine) (3*word.length+4)
      (⟨some (.copy i (.read false)),none,s⟩:Cfg d)
      ⟨some (phaseAt d (i.val+1)),none,Function.update s (duplicateKey i) word⟩:=by
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (copyLayout i) (Phase.copy i) (fun _=>phaseAt d (i.val+1))
    CopyWord.machine machine (fun _=>rfl) (CopyWord.encoded_forward_copy word none)
    (b:=⟨some (.copy i (.read false)),none,s⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> first | exact hSource | exact hDest | exact hSave | exact hRev)
  have he:t=Function.update s (duplicateKey i) word:=by
    funext j
    by_cases hh:∃k,j=(copyLayout i).slot k
    · obtain ⟨k,rfl⟩:=hh
      have e:=congrFun hp k
      change List.map id _=_ at e
      rw [List.map_id] at e
      cases k with
      | source=>
        change t (radixKey i)=word at e
        change t (radixKey i)=Function.update s (duplicateKey i) word (radixKey i)
        rw [Function.update_of_ne (show radixKey i≠duplicateKey i from by intro he;cases he)]
        exact e.trans hSource.symm
      | saved=>
        change t .saved=[] at e
        change t .saved=Function.update s (duplicateKey i) word .saved
        rw [Function.update_of_ne (show Bank.saved≠duplicateKey i from by intro he;cases he)]
        exact e.trans hSave.symm
      | reverseCopy=>
        change t .rev=[] at e
        change t .rev=Function.update s (duplicateKey i) word .rev
        rw [Function.update_of_ne (show Bank.rev≠duplicateKey i from by intro he;cases he)]
        exact e.trans hRev.symm
      | forwardCopy=>
        change t (duplicateKey i)=word at e
        change t (duplicateKey i)=Function.update s (duplicateKey i) word (duplicateKey i)
        rw [Function.update_self]
        exact e
    · have h0:=hf j (fun k hk=>hh ⟨k,hk⟩)
      have hn:j≠duplicateKey i:=fun e=>hh ⟨.forwardCopy,e⟩
      rw [Function.update_of_ne hn]
      exact h0
  rw [he] at ht
  exact ht

def loaded (r:Fin (d+1)→ℕ) (s:Bank d→List Bool) (n:ℕ):Bank d→List Bool
  | .global (.cap (.axis (.hi i)))=>if i.val<n then List.replicate (r i-1) false else s (duplicateKey i)
  | k=>s k

theorem loaded_step (r:Fin (d+1)→ℕ) (s:Bank d→List Bool) (n:ℕ) (hn:n<d+1):
    Function.update (loaded r s n) (duplicateKey ⟨n,hn⟩) (List.replicate (r ⟨n,hn⟩-1) false)=loaded r s (n+1):=by
  funext k
  by_cases he:k=duplicateKey ⟨n,hn⟩
  · subst k;simp [loaded,duplicateKey]
  · rw [Function.update_of_ne he]
    cases k with
    | global k=>cases k with
      | cap k=>cases k with
        | axis k=>cases k with
          | hi i=>
            have hi:i.val≠n:=by intro e;have hi:i=⟨n,hn⟩:=Fin.ext e;subst i;exact he rfl
            have hm:i.val<n↔i.val<n+1:=by omega
            simp [loaded,hm]
          | lo i=>rfl
        | count=>rfl
      | «calc» k=>rfl
    | _=>rfl

def copyPrice (r:Fin (d+1)→ℕ) (n:ℕ):ℕ:=
  (((List.ofFn r).drop n).map fun a=>3*(a-1)+4).sum
theorem copyAllFrom (r:Fin (d+1)→ℕ) (s:Bank d→List Bool)
    (hsrc:∀i,s (radixKey i)=List.replicate (r i-1) false)
    (hdst:∀i,s (duplicateKey i)=[]) (hSave:s .saved=[]) (hRev:s .rev=[])
    (j n:ℕ) (h:j+n=d+1):
    Ticks (TM2.step machine) (copyPrice r j)
      (⟨some (phaseAt d j),none,loaded r s j⟩:Cfg d) ⟨some (.global (.cap .push)),none,loaded r s (d+1)⟩:=by
  induction n generalizing j with
  | zero=>
    have hj:j=d+1:=by omega
    subst j
    have hp:(List.ofFn r).drop (d+1)=[]:=by apply List.drop_eq_nil_of_le;simp
    rw [copyPrice,hp]
    simp [phaseAt]
    exact Ticks.nil _
  | succ n ih=>
    have hj:j<d+1:=by omega
    let i:Fin (d+1):=⟨j,hj⟩
    have hsrc':loaded r s j (radixKey i)=List.replicate (r i-1) false:=hsrc i
    have hdst':loaded r s j (duplicateKey i)=[]:=by
      change (if i.val<j then List.replicate (r i-1) false else s (duplicateKey i))=[]
      rw [ite_eq_right (by simp [i])]
      exact hdst i
    have h1:=copyStep i (loaded r s j) _ hsrc' hdst' hSave hRev
    rw [List.length_replicate,loaded_step r s j hj] at h1
    have h2:=ih (j+1) (by omega)
    have hp:(List.ofFn r).drop j=r i::(List.ofFn r).drop (j+1):=by
      rw [List.drop_eq_getElem_cons (by simpa using hj),List.getElem_ofFn]
    have hc:copyPrice r j=3*(r i-1)+4+copyPrice r (j+1):=by rw [copyPrice,hp];rfl
    rw [phaseAt,dite_eq_left hj,hc]
    exact ticks_join h1 h2
theorem copyAll (r:Fin (d+1)→ℕ) (s:Bank d→List Bool)
    (hsrc:∀i,s (radixKey i)=List.replicate (r i-1) false)
    (hdst:∀i,s (duplicateKey i)=[]) (hSave:s .saved=[]) (hRev:s .rev=[]):
    Ticks (TM2.step machine) (copyPrice r 0)
      (⟨some (phaseAt d 0),none,s⟩:Cfg d) ⟨some (.global (.cap .push)),none,loaded r s (d+1)⟩:=by
  have h0:loaded r s 0=s:=by
    funext k
    cases k with
    | global k=>cases k with
      | cap k=>cases k with
        | axis k=>cases k <;> simp [loaded,duplicateKey]
        | count=>rfl
      | «calc» k=>rfl
    | _=>rfl
  have H:=copyAllFrom r s hsrc hdst hSave hRev 0 (d+1) (by simp)
  rw [h0] at H
  exact H


def trialSlot (retained:Bool):TrialEvaluate.Field→Bank d
  | .incidence=>if retained then retainedKey d else originalKey d
  | .weights=>.ready (RawRationalReady.costSlot .weights)
  | .D=>.ready (RawRationalReady.costSlot .D)
  | .residual=>.ready (.raw (RawRationalInput.maskSlot .residual))
  | .zeroNum=>.ready (RawRationalReady.costSlot .zeroNum)
  | .zeroCount=>.ready (RawRationalReady.costSlot .zeroCount)

section Source
open RawSmallSource RawAuxiliarySource
open SharpSparseBases.Algorithm AxisClearedWeights
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
abbrev Cell:=GridCell (Fin R) (Fin N) Z

theorem globalRun (r:Fin (d+1)→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U)
    (order:List (Recount.Label R N Z)) (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z)))
    (hnd:∀c,(inc c).Nodup) (B:ℕ) (hB:∀c,(orderedThin inc c).card≤B)
    (hMin:0<representativeMin (orderedThin inc)) (s:Bank d→List Bool)
    (hinput:∀ k,s (globalSlot k)=
      (GlobalA.cfg (some (.cap .push)) none (initialState r) 0
        (Recount.recountWire (Recount.sourceRequests order (ThinScan.sourceRetained inc))) 0 0).stk k):
    let V:=(List.ofFn r).prod
    let qs:=Recount.sourceRequests order (ThinScan.sourceRetained inc)
    let m:=representativeMin (orderedThin inc)
    ∃ n≤GlobalA.globalClock (d+1) U V B m qs,∃ z,
      Ticks (TM2.step machine) n (⟨some (.global (.cap .push)),none,s⟩:Cfg d) ⟨some (.done false),none,z⟩ ∧
      (∀ k,z (globalSlot k)=(GlobalA.cfg none none (iterate (initialState r) V) 0
        (Recount.recountWire qs) m (actualA V (orderedThin inc))).stk k) ∧
      (∀ j,(∀ k,j≠globalSlot k)→z j=s j):=by
  intro V qs m
  obtain ⟨n,hn,hT⟩:=GlobalA.encoded_globalA r hr U hU order inc hnd B hB hMin
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next (globalLayout d) Phase.global (fun _=>.done false)
    GlobalA.machine machine (fun _=>rfl) hT (b:=⟨some (.global (.cap .push)),none,s⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];exact hinput k)
  refine ⟨n,hn,z,hz,?_,hf⟩
  intro k;have hh:=congrFun hp k;change List.map id (z (globalSlot k))=_ at hh;rw [List.map_id] at hh;exact hh

theorem encoded_source_small (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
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
      (∀ f,z (trialSlot false f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr) qs (List.replicate C true) f):=by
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
  refine ⟨n+copyPrice r 0+t+1,hTotal,z,ticks_join (ticks_join (ticks_join hA hBRun) hz) hlast,zA,zMin,?_,zMask,?_,?_⟩
  · intro i
    have H:=zMask (.radix (Fin.castSucc i))
    change z (radixKey i)=List.replicate (sizes (Fin.castSucc i)-1) false at H
    rw [←hrS i] at H
    exact H
  · exact zStatic true
  · exact zStatic false

end Source
end SharpSparseBases.Algorithm.Binary.RawRationalGlobal
