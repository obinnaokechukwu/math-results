module
public import SharpSparseBases.AlgorithmMachineRawGuard
public import SharpSparseBases.AlgorithmMachineRawIncidencePrep
public import SharpSparseBases.AlgorithmMachineExpandFields
public import SharpSparseBases.AlgorithmMachineInitialMasks
import Mathlib.Tactic

/-! Raw rational input header, exact guarded incidence and mask preparation. Extra fraction fields retained; no auxiliary weight computation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawRationalInput
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank (h:ℕ) | guard (k:RawGuard.Bank (3*h)) |
  expand (k:ExpandFields.Bank (h+1)) | incidence (k:RawIncidencePrep.Bank) | masks (k:InitialMasks.Bank h)
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ) | guard (q:RawGuard.Phase (3*h)) | reset |
  expand (q:ExpandFields.Phase (h+1)) | incidence (q:RawIncidencePrep.Phase) | masks (q:InitialMasks.Phase h) | done (large:Bool)
deriving DecidableEq,Repr
noncomputable section
deriving instance Fintype for Phase
end
instance (h:ℕ):Inhabited (Phase h):=⟨.reset⟩
abbrev Alphabet (h:ℕ) (_:Bank h):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (h:ℕ):=TM2.Cfg (Alphabet h) (Phase h) Register
abbrev Stmt (h:ℕ):=TM2.Stmt (Alphabet h) (Phase h) Register
variable {h:ℕ}

def guardLayout (h:ℕ):Layout (RawGuard.Alphabet (3*h)) (Alphabet h):=⟨⟨Bank.guard,fun _ _ e=>Bank.guard.inj e⟩,fun _=>Equiv.refl Bool⟩
/-- Index zero is m; all remaining indices are the actual axis sizes.
Raw header index zero N is not duplicated in the expansion slots. -/
def fieldKey (i:Fin (h+1)):Fin (3*h+2):=⟨i.val+1,by omega⟩
theorem fieldKey_injective :Function.Injective (fieldKey (h:=h)):=by
  intro a b he;apply Fin.ext;have hv:=congrArg Fin.val he;change a.val+1=b.val+1 at hv;omega
def expandSlot :ExpandFields.Bank (h+1)→Bank h
  | .word i=>.guard (.header (.field (fieldKey i))) | k=>.expand k
def expandBack :Bank h→ExpandFields.Bank (h+1)
  | .guard (.header (.field i))=>if hi:i.val≤h+1 then .word ⟨i.val-1,by omega⟩ else .temp .work
  | .expand k=>k
  | _=>.temp .work
theorem expand_inverse:Function.LeftInverse (expandBack (h:=h)) expandSlot:=by
  intro k
  cases k with
  | word i=>simp [expandSlot,expandBack,fieldKey];omega
  | _=>rfl
def expandLayout (h:ℕ):Layout (ExpandFields.Alphabet (h+1)) (Alphabet h):=
  ⟨⟨expandSlot,expand_inverse.injective⟩,fun _=>Equiv.refl Bool⟩

def incidenceSlot:RawIncidencePrep.Bank→Bank h
  | .expand .stream=>.guard (RawGuard.guardSlot (.reps .stream))
  | k=>.incidence k
def incidenceBack:Bank h→RawIncidencePrep.Bank
  | .incidence k=>k | _=>.expand .stream
theorem incidence_inverse:Function.LeftInverse (incidenceBack (h:=h)) incidenceSlot:=by
  intro k
  cases k with
  | expand k=>cases k <;> rfl
  | _=>rfl
def incidenceLayout (h:ℕ):Layout RawIncidencePrep.Alphabet (Alphabet h):=
  ⟨⟨incidenceSlot,incidence_inverse.injective⟩,fun _=>Equiv.refl Bool⟩

def targetIndex (h:ℕ):Fin (h+1):=⟨0,by omega⟩
def axisIndex (i:Fin h):Fin (h+1):=⟨i.val+1,by omega⟩
def maskSlot:InitialMasks.Bank h→Bank h
  | .axis i=>.expand (.unary (axisIndex i))
  | .targets=>.expand (.unary (targetIndex h))
  | k=>.masks k
theorem axisIndex_injective:Function.Injective (axisIndex (h:=h)):=by
  intro a b he;apply Fin.ext;have hh:=congrArg Fin.val he;change a.val+1=b.val+1 at hh;omega
theorem axis_target_ne (i:Fin h):axisIndex i≠targetIndex h:=by
  intro he;have hv:=congrArg Fin.val he;change i.val+1=0 at hv;omega
def maskBack:Bank h→InitialMasks.Bank h
  | .expand (.unary i)=>if hi : (0 : ℕ) < i.val then .axis ⟨i.val-1,by omega⟩ else .targets
  | .masks k=>k
  | _=>.saved
theorem mask_inverse:Function.LeftInverse (maskBack (h:=h)) maskSlot:=by
  intro k
  cases k with
  | axis i=>simp [maskSlot,maskBack,axisIndex]
  | targets=>simp [maskSlot,maskBack,targetIndex]
  | _=>rfl
def maskLayout (h:ℕ):Layout (InitialMasks.Alphabet h) (Alphabet h):=
  ⟨⟨maskSlot,mask_inverse.injective⟩,fun _=>Equiv.refl Bool⟩

def machine :Phase h→Stmt h
  | .guard q=>relocate (guardLayout h) Phase.guard (fun r=>if r.getD false then .done true else .reset) (RawGuard.machine h q)
  | .reset=>.load (fun _=>none) (.goto fun _=>.expand (ExpandFields.phaseAt (h+1) 0))
  | .expand q=>relocate (expandLayout h) Phase.expand (fun _=>.incidence (.expand .request)) (ExpandFields.machine q)
  | .incidence q=>relocate (incidenceLayout h) Phase.incidence (fun _=>.masks (InitialMasks.phaseAt h 0)) (RawIncidencePrep.machine q)
  | .masks q=>relocate (maskLayout h) Phase.masks (fun _=>.done false) (InitialMasks.machine q)
  | .done _=>.halt

def expandSizes (m:ℕ) (sizes:Fin h→ℕ):Fin (h+1)→ℕ:=Fin.cases m sizes
def input (fields:Fin (3*h+2)→List Bool) (rs:List SparseRepresentatives.Request):Cfg h:=
  ⟨some (.guard (.header (RawHeader.phaseAt (3*h+2) 0))),none,fun
    | .guard k=>(RawGuard.input fields rs).stk k
    | _=>[]⟩

/-- Exact general stage transport. The theorem returns the actual physical
frame and checked child projections; no stage is an oracle assignment. -/
theorem stage {J P:Type} [DecidableEq J] (e:Layout (fun _:J=>Bool) (Alphabet h))
    (tag:P→Phase h) (finish:Register→Phase h) (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (hcode:∀q,machine (tag q)=relocate e tag finish (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:J=>Bool) P Register} {v:Register} {out:J→List Bool}
    (hr:Ticks (TM2.step child) n a ⟨none,v,out⟩)
    {s:Bank h→List Bool} {q:P} (hs:Related e tag finish a ⟨some (tag q),a.var,s⟩):
    ∃ t,Ticks (TM2.step machine) n ⟨some (tag q),a.var,s⟩ ⟨some (finish v),v,t⟩ ∧
      project e t=out ∧ (∀j,(∀k,j≠e.slot k)→t j=s j):=
  halt_to_next e tag finish child machine hcode hr hs


theorem guardRun (w N m:ℕ) (hw:0<w) (hn:N<2^w) (hm:0<m) (hmb:m<2^w) (hf:m^(2*h)<2^w)
    (fields:Fin (3*h+2)→List Bool) (fN:fields (RawGuard.nKey (3*h))=bits w N) (fm:fields (RawGuard.mKey (3*h))=bits w m) (rs:List SparseRepresentatives.Request):
    ∃ n≤RawHeader.costFrom fields 0+1+(2*w+5)+1+SparseFallback.clock w h rs+1,∃ s,
      Ticks (TM2.step machine) n (input fields rs)
      ⟨some (if m^(2*h)<N then .done true else .reset),some (decide (m^(2*h)<N)),s⟩ ∧
      (∀ k,s (.guard (RawGuard.guardSlot k))=(SparseFallback.final (decide (m^(2*h)<N)) w h N m rs).stk k) ∧
      (∀ i,i≠RawGuard.nKey (3*h)→i≠RawGuard.mKey (3*h)→s (.guard (.header (.field i)))=fields i) ∧
      (∀ j,(∀ k,j≠Bank.guard k)→s j=[]):=by
  obtain ⟨n,hn',z,hr,hz,hExtra⟩:=RawGuard.encoded_raw_branch h w N m hw hn hm hmb hf
    fields fN fm rs
  obtain ⟨s,hs,hp,hFrame⟩:=halt_to_next (guardLayout h) Phase.guard (fun r=>if r.getD false then .done true else .reset)
    (RawGuard.machine h) machine (fun _=>rfl) hr (b:=input fields rs)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have eq (k:RawGuard.Bank (3*h)):s (.guard k)=z k:=by
    have hh:=congrFun hp k;change List.map id (s (.guard k))=z k at hh;rw [List.map_id] at hh;exact hh
  refine ⟨n,hn',s,?_,fun k=>(eq _).trans (hz k),fun i hi hn=>(eq _).trans (hExtra i hi hn),?_⟩
  · simpa using hs
  · intro j hj;cases j with
    | guard k=>exact False.elim (hj k rfl)
    | _=>exact hFrame _ hj

theorem expansionRun (w N m:ℕ) (xs:Fin (h+1)→ℕ) (hx:∀i,xs i<2^w) (hsmall:N≤m^(2*h)) (hcoord:∀i,xs i≤N)
    (s:Bank h→List Bool) (hs:∀ k,s (expandSlot k)=(ExpandFields.input w xs).stk k):
    ∃ n≤(h+1)*GuardedExpand.guardedPrice w h m+1,∃ t,
      Ticks (TM2.step machine) n ⟨some (.expand (ExpandFields.phaseAt (h+1) 0)),none,s⟩
        ⟨some (.incidence (.expand .request)),none,t⟩ ∧
      (∀ k,t (expandSlot k)=(ExpandFields.output w xs).stk k) ∧
      (∀ j,(∀ k,j≠expandSlot k)→t j=s j):=by
  obtain ⟨n,hn,hr⟩:=ExpandFields.encoded_expansions w h m N xs hx hsmall hcoord
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (expandLayout h) Phase.expand (fun _=>.incidence (.expand .request))
    ExpandFields.machine machine (fun _=>rfl) hr (b:=⟨some (.expand (ExpandFields.phaseAt (h+1) 0)),none,s⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];exact hs k)
  refine ⟨n,hn,t,ht,?_,hf⟩
  intro k;have hh:=congrFun hp k;change List.map id (t (expandSlot k))=_ at hh;rw [List.map_id] at hh;exact hh

theorem incidenceRun (rs:List SparseExpand.Request) (hr:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h)
    (s:Bank h→List Bool) (hs:∀ k,s (incidenceSlot k)=(RawIncidencePrep.input rs).stk k):
    ∃ n≤RawIncidencePrep.clock rs,∃ t,
      Ticks (TM2.step machine) n ⟨some (.incidence (.expand .request)),none,s⟩
        ⟨some (.masks (InitialMasks.phaseAt h 0)),none,t⟩ ∧
      (∀ k,t (incidenceSlot k)=(RawIncidencePrep.output rs (ThinScan.outputWire (SparseExpand.decodeRequests rs))).stk k) ∧
      (∀ j,(∀ k,j≠incidenceSlot k)→t j=s j):=by
  obtain ⟨n,hn,hT⟩:=RawIncidencePrep.encoded_prepare rs h hr
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (incidenceLayout h) Phase.incidence (fun _=>.masks (InitialMasks.phaseAt h 0))
    RawIncidencePrep.machine machine (fun _=>rfl) hT (b:=⟨some (.incidence (.expand .request)),none,s⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];exact hs k)
  refine ⟨n,hn,t,ht,?_,hf⟩
  intro k;have hh:=congrFun hp k;change List.map id (t (incidenceSlot k))=_ at hh;rw [List.map_id] at hh;exact hh

theorem maskRun (sizes:Fin h→ℕ) (m:ℕ) (s:Bank h→List Bool)
    (hs:∀ k,s (maskSlot k)=(InitialMasks.input sizes m).stk k):
    ∃ t,Ticks (TM2.step machine) (InitialMasks.cost sizes 0+(2*m+3)+1)
      ⟨some (.masks (InitialMasks.phaseAt h 0)),none,s⟩ ⟨some (.done false),none,t⟩ ∧
      (∀ k,t (maskSlot k)=(InitialMasks.output sizes m).stk k) ∧
      (∀ j,(∀ k,j≠maskSlot k)→t j=s j):=by
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (maskLayout h) Phase.masks (fun _=>.done false)
    InitialMasks.machine machine (fun _=>rfl) (InitialMasks.encoded_masks sizes m)
    (b:=⟨some (.masks (InitialMasks.phaseAt h 0)),none,s⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];exact hs k)
  refine ⟨t,ht,?_,hf⟩
  intro k;have hh:=congrFun hp k;change List.map id (t (maskSlot k))=_ at hh;rw [List.map_id] at hh;exact hh



def smallClock (w m:ℕ) (sizes:Fin h→ℕ) (fields:Fin (3*h+2)→List Bool) (rs:List SparseRepresentatives.Request):ℕ:=
  RawHeader.costFrom fields 0+1+(2*w+5)+1+SparseFallback.clock w h rs+1+
    1+((h+1)*GuardedExpand.guardedPrice w h m+1)+RawIncidencePrep.clock rs+
    (InitialMasks.cost sizes 0+(2*m+3)+1)+1
theorem encoded_small (w N m:ℕ) (hw:0<w) (hn:N<2^w)
    (hm:0<m) (hmb:m<2^w) (hpow:m^(2*h)<2^w)
    (sizes:Fin h→ℕ) (hsize:∀i,sizes i≤N) (hmN:m≤N) (hsmall:N≤m^(2*h))
    (fields:Fin (3*h+2)→List Bool)
    (fN:fields (RawGuard.nKey (3*h))=bits w N) (fm:fields (RawGuard.mKey (3*h))=bits w m)
    (fsize:∀i,fields (fieldKey i)=bits w (expandSizes m sizes i))
    (rs:List SparseExpand.Request) (hr:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h):
    ∃ n≤smallClock w m sizes fields rs,∃ z,Ticks (TM2.step machine) n (input fields rs) ⟨none,none,z⟩ ∧
      z (.guard (.header (.field (RawGuard.nKey (3*h)))))=bits w N ∧
      z (incidenceSlot (.expand .output))=Recount.recountWire (SparseExpand.decodeRequests rs) ∧
      z (incidenceSlot (.thin .output))=ThinScan.outputWire (SparseExpand.decodeRequests rs) ∧
      (∀ k,z (maskSlot k)=(InitialMasks.output sizes m).stk k) ∧
      (∀ (i : Fin (3*h+2)), (h+2 : ℕ) ≤ i.val → z (.guard (.header (.field i)))=fields i):=by
  obtain ⟨ng,hng,g,hg,gP,gExtra,gF⟩:=guardRun w N m hw hn hm hmb hpow fields fN fm rs
  have hnot:¬m^(2*h)<N:=not_lt.mpr hsmall
  simp only [hnot,ite_false,decide_false] at hg gP
  have gN:g (.guard (.header (.field (RawGuard.nKey (3*h)))))=bits w N:=gP .N
  have gM:g (.guard (.header (.field (RawGuard.mKey (3*h)))))=bits w m:=gP (.power (.inl .factor))
  have gRaw:g (incidenceSlot (.expand .stream))=SparseRepresentatives.inputWire rs:=gP (.reps .stream)
  have hreset:Ticks (TM2.step machine) 1 (⟨some .reset,some false,g⟩:Cfg h)
    ⟨some (.expand (ExpandFields.phaseAt (h+1) 0)),none,g⟩:=ticks_one rfl
  let xs:=expandSizes m sizes
  have hxN:∀i,xs i≤N:=by intro i;refine Fin.cases hmN (fun j=>hsize j) i
  have hx:∀i,xs i<2^w:=fun i=>(hxN i).trans_lt hn
  have hExpand:∀ k,g (expandSlot k)=(ExpandFields.input w xs).stk k:=by
    intro k
    cases k with
    | word i=>
      refine Fin.cases ?_ (fun j=>?_) i
      · exact gM
      · have hn0:fieldKey j.succ≠RawGuard.nKey (3*h):=by
          intro he;have hv:=congrArg Fin.val he;change j.val+1+1=0 at hv;omega
        have hm0:fieldKey j.succ≠RawGuard.mKey (3*h):=by
          intro he;have hv:=congrArg Fin.val he;change j.val+1+1=1 at hv;omega
        exact (gExtra (fieldKey j.succ) hn0 hm0).trans (fsize j.succ)
    | _=>exact gF _ (by intro k e;cases e)
  obtain ⟨ne,hne,b,herun,bP,bF⟩:=expansionRun w N m xs hx hsmall hxN g hExpand
  have freshInc:∀ k:RawIncidencePrep.Bank,b (.incidence k)=[]:=by
    intro k
    exact (bF (.incidence k) (fun j e=>by cases j <;> cases e)).trans
      (gF (.incidence k) (by intro j e;cases e))
  have hInc:∀ k,b (incidenceSlot k)=(RawIncidencePrep.input rs).stk k:=by
    intro k
    cases k with
    | expand k=>cases k with
      | stream=>exact (bF (.guard (.header .stream)) (fun j e=>by cases j <;> cases e)).trans gRaw
      | convert k=>cases k <;> exact freshInc _
      | rev=>exact freshInc _
      | output=>exact freshInc _
    | thin k=>cases k with
      | pair k=>cases k <;> exact freshInc _
      | _=>exact freshInc _
    | save=>exact freshInc _
    | rev=>exact freshInc _
  obtain ⟨ni,hni,c,hirun,cP,cF⟩:=incidenceRun rs hr b hInc
  have hMask:∀ k,c (maskSlot k)=(InitialMasks.input sizes m).stk k:=by
    intro k
    cases k with
    | axis i=>exact (cF (.expand (.unary (axisIndex i))) (fun j e=>by cases j with | expand j=>cases j <;> cases e | _=>cases e)).trans (bP (.unary (axisIndex i)))
    | targets=>exact (cF (.expand (.unary (targetIndex h))) (fun j e=>by cases j with | expand j=>cases j <;> cases e | _=>cases e)).trans (bP (.unary (targetIndex h)))
    | saved | mask | residual | radix _ | spare=>
      exact (cF _ (fun j e=>by cases j with | expand j=>cases j <;> cases e | _=>cases e)).trans
        ((bF _ (fun j e=>by cases j <;> cases e)).trans (gF _ (by intro j e;cases e)))
  obtain ⟨z,hmrun,zP,zF⟩:=maskRun sizes m c hMask
  have hstop:Ticks (TM2.step machine) 1 (⟨some (.done false),none,z⟩:Cfg h) ⟨none,none,z⟩:=ticks_one rfl
  have preserve (i:Fin (3*h+2)) (hi:∀j,i≠fieldKey j):
      z (.guard (.header (.field i)))=g (.guard (.header (.field i))):=by
    exact (zF _ (fun j e=>by cases j <;> cases e)).trans
      ((cF _ (fun j e=>by cases j with | expand k=>cases k <;> cases e | _=>cases e)).trans
        (bF _ (fun j e=>by cases j with
          | word j=>exact hi j (RawHeader.Bank.field.inj (RawGuard.Bank.header.inj (Bank.guard.inj e)))
          | _=>cases e)))
  refine ⟨ng+1+ne+ni+(InitialMasks.cost sizes 0+(2*m+3)+1)+1,by unfold smallClock;omega,z,
    ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hg hreset) herun) hirun) hmrun) hstop,?_,?_,?_,zP,?_⟩
  · exact (preserve _ (by intro j e;have hv:=congrArg Fin.val e;change 0=j.val+1 at hv;omega)).trans gN
  · exact (zF _ (fun j e=>by cases j <;> cases e)).trans (cP (.expand .output))
  · exact (zF _ (fun j e=>by cases j <;> cases e)).trans (cP (.thin .output))
  · intro i hi
    have H:∀j,i≠fieldKey j:=by
      intro j e;have hv:=congrArg Fin.val e;change i.val=j.val+1 at hv;omega
    have hn0:i≠RawGuard.nKey (3*h):=by intro e;have hv:=congrArg Fin.val e;change i.val=0 at hv;omega
    have hm0:i≠RawGuard.mKey (3*h):=by intro e;have hv:=congrArg Fin.val e;change i.val=1 at hv;omega
    exact (preserve i H).trans (gExtra i hn0 hm0)

theorem encoded_large (w N m:ℕ) (hw:0<w) (hn:N<2^w) (hm:0<m) (hmb:m<2^w) (hpow:m^(2*h)<2^w)
    (fields:Fin (3*h+2)→List Bool) (fN:fields (RawGuard.nKey (3*h))=bits w N) (fm:fields (RawGuard.mKey (3*h))=bits w m)
    (rs:List SparseRepresentatives.Request) (hlarge:m^(2*h)<N):
    ∃ n≤RawHeader.costFrom fields 0+1+(2*w+5)+1+SparseFallback.clock w h rs+2,∃ z,
      Ticks (TM2.step machine) n (input fields rs) ⟨none,some true,z⟩ ∧
      z (.guard (RawGuard.guardSlot (.reps .output)))=(SparseRepresentatives.output rs).stk .output ∧
      (∀ j,(∀ k,j≠Bank.guard k)→z j=[]):=by
  obtain ⟨n,hn',z,hr,hp,_,hf⟩:=guardRun w N m hw hn hm hmb hpow fields fN fm rs
  simp only [hlarge,ite_true,decide_true] at hr hp
  have hstop:Ticks (TM2.step machine) 1 (⟨some (.done true),some true,z⟩:Cfg h) ⟨none,some true,z⟩:=ticks_one rfl
  exact ⟨n+1,by omega,z,ticks_join hr hstop,hp (.reps .output),hf⟩

theorem stack_calls (p:Phase h):stackCalls (machine p)≤2*h+4:=by
  cases p with
  | guard q=>rw [machine,relocate_calls];exact RawGuard.stack_calls h q
  | reset=>simp [machine,stackCalls]
  | expand q=>rw [machine,relocate_calls];exact (ExpandFields.stack_calls q).trans (by omega)
  | incidence q=>rw [machine,relocate_calls];exact (RawIncidencePrep.stack_calls q).trans (by omega)
  | masks q=>rw [machine,relocate_calls];exact (InitialMasks.stack_calls q).trans (by omega)
  | done b=>simp [machine,stackCalls]
end SharpSparseBases.Algorithm.Binary.RawRationalInput
