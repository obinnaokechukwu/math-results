module
public import SharpSparseBases.AlgorithmMachineRawAuxiliaryReady
public import SharpSparseBases.AlgorithmMachineRawAuxiliarySource
public import SharpSparseBases.AlgorithmMachineGlobalA
public import SharpSparseBases.AlgorithmMachineTrialEvaluate
public import SharpSparseBases.AlgorithmSourceProgram
import Mathlib.Tactic

/-! Actual initial A from the raw auxiliary prepared state. Each original
row/middle radix tail is paid-forward-copied into a distinct GlobalA
odometer owner, preserving original physical radix for later rounds.
The retained incidence owner supplies the actual minimum. Original
incidence and all costs/masks remain framed. No odometer reset assumed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawGlobalReady
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open LocalOdometer (initialState iterate)
inductive Bank (d:ℕ) | ready (k:RawAuxiliaryReady.Bank (d+2)) | global (k:GlobalA.Bank (d+1)) | saved | rev
deriving DecidableEq,Repr,Fintype
inductive Phase (d:ℕ) | ready (q:RawAuxiliaryReady.Phase (d+2)) | copy (i:Fin (d+1)) (q:CopyWord.Phase) |
  global (q:GlobalA.Phase (d+1)) | done (large:Bool)
deriving DecidableEq,Repr
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Register
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Register
variable {d:ℕ}
def radixKey (i:Fin (d+1)):Bank d:=.ready (.raw (RawSmallPrep.maskSlot (.radix (Fin.castSucc i))))
def duplicateKey (i:Fin (d+1)):Bank d:=.global (.cap (.axis (.hi i)))
def retainedKey (d:ℕ):Bank d:=.ready (.raw (RawSmallPrep.incidenceSlot (.thin .output)))
def originalKey (d:ℕ):Bank d:=.ready (.raw (RawSmallPrep.incidenceSlot (.expand .output)))
def AKey (d:ℕ):Bank d:=.global (.calc (.div .out))
def minKey (d:ℕ):Bank d:=.global (.calc (.min .least))
def readyLayout (d:ℕ):Layout (RawAuxiliaryReady.Alphabet (d+2)) (Alphabet d):=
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
  | .ready q=>relocate (readyLayout d) Phase.ready finishReady (RawAuxiliaryReady.machine q)
  | .copy i q=>relocate (copyLayout i) (Phase.copy i) (fun _=>phaseAt d (i.val+1)) (CopyWord.machine q)
  | .global q=>relocate (globalLayout d) Phase.global (fun _=>.done false) (GlobalA.machine q)
  | .done _=>.halt

def input (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (rs:List SparseRepresentatives.Request):Cfg d:=
  ⟨some (.ready (.raw (.guard (.header (RawHeader.phaseAt (d+2+2) 0))))),none,fun
    | .ready k=>(RawAuxiliaryReady.input w N m sizes rs).stk k | _=>[]⟩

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
  | .weights=>.ready (RawAuxiliaryReady.costSlot .weights)
  | .D=>.ready (RawAuxiliaryReady.costSlot .D)
  | .residual=>.ready (.raw (RawSmallPrep.maskSlot .residual))
  | .zeroNum=>.ready (RawAuxiliaryReady.costSlot .zeroNum)
  | .zeroCount=>.ready (RawAuxiliaryReady.costSlot .zeroCount)

section Source
open RawSmallSource RawAuxiliarySource
open SharpSparseBases.Algorithm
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

theorem radix_size_eq (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup) (i:Fin (d+1)):
    GlobalA.radices R Z i=axisSizes R N order (Fin.castSucc i):=by
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · have he:(order j).length=Fintype.card (Z j):=order_length_card order ho hnd j
    change Fintype.card (Z j)=(Fin.lastCases N (fun i=>(order i).length) (Fin.castSucc j))
    simpa using he.symm

theorem request_cells_le (r:SparseRepresentatives.Request):r.length≤(SparseRepresentatives.requestWire r).length:=by
  induction r with
  | nil=>simp [SparseRepresentatives.requestWire]
  | cons a as ih=>
    have he:(SparseRepresentatives.requestWire (a::as)).length=1+(SparseRepresentatives.cellWire a).length+
        (SparseRepresentatives.requestWire as).length:=by simp [SparseRepresentatives.requestWire,List.length_flatMap];omega
    rw [List.length_cons,he];omega
theorem member_request_le (rs:List SparseRepresentatives.Request) (r:SparseRepresentatives.Request) (hr:r∈rs):
    r.length≤(SparseRepresentatives.inputWire rs).length:=by
  induction rs with
  | nil=>simp at hr
  | cons a as ih=>
    have he:(SparseRepresentatives.inputWire (a::as)).length=1+(SparseRepresentatives.requestWire a).length+
        (SparseRepresentatives.inputWire as).length:=by simp [SparseRepresentatives.inputWire,List.length_flatMap];omega
    rw [he]
    rcases List.mem_cons.mp hr with rfl|hr
    · have h:=request_cells_le r;omega
    · have h:=ih hr;omega

theorem actual_min_pos (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z))) (hC:0<C) (hE:∀c,inc c≠[]):
    0<representativeMin (orderedThin inc):=by
  obtain ⟨⟨c,hc⟩,_⟩:=representativeMin_spec (orderedThin inc) hC
  have hE':∀ c,(inc c).toFinset.Nonempty:=by
    intro a
    obtain ⟨x,xs,e⟩:=List.exists_cons_of_ne_nil (hE a)
    exact ⟨x,List.mem_toFinset.mpr (e ▸ List.mem_cons.mpr (Or.inl rfl))⟩
  rw [←hc]
  exact Finset.card_pos.mpr (orderedThin_nonempty inc hE' c)

theorem retained_count_bound (order:∀i,List (Z i)) (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z))) (w:ℕ)
    (c:Fin C):
    (orderedThin inc c).card≤(SparseRepresentatives.inputWire
      (SparseExpand.encodeBinary w (reqs order inc))).length:=by
  let r:SparseRepresentatives.Request:=((inc c).map (Recount.sourceCell (GreedyBox.canonicalOrder order))).map fun x=>x.map (bits w)
  have hR:r∈SparseExpand.encodeBinary w (reqs order inc):=by
    apply List.mem_map.mpr
    exact ⟨_,List.mem_ofFn.mpr ⟨c,rfl⟩,rfl⟩
  calc
    _≤(inc c).toFinset.card:=Finset.card_le_card (orderedThin_maximal inc c).1
    _≤(inc c).length:=List.toFinset_card_le (inc c)
    _=r.length:=by simp [r]
    _≤_:=member_request_le _ _ hR

omit [∀i,DecidableEq (Z i)] in
theorem source_radices_pos (r:Fin (d+1)→ℕ) (hr:∀i,r i=GlobalA.radices R Z i)
    (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z))) (hC:0<C) (hE:∀c,inc c≠[]):
    ∀ i,0<r i:=by
  obtain ⟨x,xs,e⟩:=List.exists_cons_of_ne_nil (hE ⟨0,hC⟩)
  intro i
  rw [hr]
  refine Fin.cases ?_ (fun j=>?_) i
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  · exact Fintype.card_pos_iff.mpr ⟨x.2.1 j⟩


theorem encoded_source_small (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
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
    ∃ n≤RawSmallPrep.smallClock w N C sizes raw+AuxiliaryCostState.price sizes w W+1+
      copyPrice r 0+GlobalA.globalClock (d+1) N V S m ret+1,∃ z,
      Ticks (TM2.step machine) n (input w N C sizes raw) ⟨none,none,z⟩ ∧
      z (AKey d)=UnaryCeilDiv.tok (actualA V (orderedThin inc)) ∧
      z (minKey d)=UnaryMin.tokens m ∧
      (∀ i,z (radixKey i)=List.replicate (r i-1) false) ∧
      (∀ k,z (.ready (.raw (RawSmallPrep.maskSlot k)))=(InitialMasks.output sizes C).stk k) ∧
      (∀ f,z (trialSlot true f)=TrialEvaluate.staticWords w 1 (AuxiliaryCostWire.costs sizes W) ret (List.replicate C true) f) ∧
      (∀ f,z (trialSlot false f)=TrialEvaluate.staticWords w 1 (AuxiliaryCostWire.costs sizes W) qs (List.replicate C true) f):=by
  intro sizes r V W qs ret raw S m
  have hZ:∀i,(order i).length≤N:=fun i=>(order_length_card order ho hoNodup i).trans_le (hZcard i)
  have hRank:=sourceRanks order ho hR hZ inc
  have hFit:∀ a∈qs,∀b∈a,∀j∈b,j<2^w:=fun a h b hb j hj=>(hRank a h b hb j hj).trans hRankFit
  have hd:SparseExpand.decodeRequests raw=qs:=SparseExpand.decodeBinary w qs hFit
  have hr:∀a∈SparseExpand.decodeRequests raw,∀b∈a,b.length=d+2:=by rw [hd];exact ThinScan.sourceRequests_width _ inc
  have hRet:ThinScan.outputWire qs=Recount.recountWire ret:=ThinScan.outputWire_source _ (canonical_complete order ho) inc
  obtain ⟨n,hn',s,hT,hO,hR',hM,hCState⟩:=RawAuxiliaryReady.encoded_small w N C hw hN hn hl hC hcm hpow ha hb
    sizes (axisSizes_le order hR hZ) hCN hsmall raw hr
  rw [hd] at hO hR'
  rw [hRet] at hR'
  obtain ⟨a,hA,ap,af⟩:=halt_to_next (readyLayout d) Phase.ready finishReady RawAuxiliaryReady.machine machine (fun _=>rfl) hT
    (b:=input w N C sizes raw) (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have aEq (k:RawAuxiliaryReady.Bank (d+2)):a (.ready k)=s k:=by
    have h:=congrFun ap k;change List.map id _=_ at h;rw [List.map_id] at h;exact h
  have hrS:∀i,r i=sizes (Fin.castSucc i):=radix_size_eq order ho hoNodup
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
  have bRaw:∀ k:RawAuxiliaryReady.Bank (d+2),b (.ready k)=a (.ready k):=fun _=>rfl
  have bRet:b (retainedKey d)=Recount.recountWire ret:=
    (bRaw _).trans ((aEq _).trans hR')
  have hrpos:∀i,0<r i:=source_radices_pos r (fun _=>rfl) inc hC hE
  have hrN:∀i,r i≤N:=by
    intro i
    rw [hrS i]
    exact axisSizes_le order hR hZ _
  have hB:∀c,(orderedThin inc c).card≤S:=by
    intro c
    have hb:=retained_count_bound order inc w c
    change (orderedThin inc c).card≤(SparseRepresentatives.inputWire raw).length at hb
    exact hb.trans (by unfold S RawSmallPrep.size RawGuard.size;omega)
  have hm:0<m:=actual_min_pos inc hC hE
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
  have zFrame:(∀ k:RawAuxiliaryReady.Bank (d+2),k≠RawAuxiliaryReady.Bank.raw (RawSmallPrep.incidenceSlot (.thin .output))→z (.ready k)=s k):=by
    intro k hk
    have hh:=hzF (.ready k) (fun j e=>by
      cases j with
      | cap j=>cases e
      | «calc» j=>cases j with
        | min j=>cases j <;> first | exact hk (Bank.ready.inj e) | cases e
        | div j=>cases e)
    exact hh.trans ((bRaw _).trans (aEq _))
  have zMask:∀ k,z (.ready (.raw (RawSmallPrep.maskSlot k)))=(InitialMasks.output sizes C).stk k:=by
    intro k
    exact (zFrame _ (by intro e;cases k <;> cases e)).trans (hM k)
  have zCosts:∀ k,z (.ready (RawAuxiliaryReady.costSlot k))=(AuxiliaryCostState.output sizes w W).stk k:=by
    intro k
    exact (zFrame _ (by intro e;cases k <;> cases e)).trans (hCState k)
  have zRet:z (retainedKey d)=Recount.recountWire ret:=hzP (.calc (.min .wire))
  have zOrig:z (originalKey d)=Recount.recountWire qs:=(zFrame _ (by intro e;cases e)).trans hO
  have zStatic:∀ (retain:Bool) f,z (trialSlot retain f)=TrialEvaluate.staticWords w 1 (AuxiliaryCostWire.costs sizes W)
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
end SharpSparseBases.Algorithm.Binary.RawGlobalReady
