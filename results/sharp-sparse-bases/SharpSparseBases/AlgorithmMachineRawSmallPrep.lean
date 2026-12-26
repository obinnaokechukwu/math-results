module
public import SharpSparseBases.AlgorithmMachineRawGuard
public import SharpSparseBases.AlgorithmMachineRawWeight
public import SharpSparseBases.AlgorithmMachineRawIncidencePrep
public import SharpSparseBases.AlgorithmMachineExpandFields
public import SharpSparseBases.AlgorithmMachineInitialMasks
import Mathlib.Tactic

/-! Physical raw entry layout and child dispatch. The source-only large
path halts with sparse binary representatives, never constructing a
unary alphabet. The small path genuinely computes W, expands size fields,
expands and thins the literal incidence, and forms the initial masks.
All aliases below are physical stack relocations. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawSmallPrep
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank (h:ℕ) | guard (k:RawGuard.Bank h) | weight (k:RawWeight.Bank) |
  expand (k:ExpandFields.Bank (h+1)) | incidence (k:RawIncidencePrep.Bank) | masks (k:InitialMasks.Bank h)
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ) | guard (q:RawGuard.Phase h) | reset | weight (q:RawWeight.Phase) |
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

def guardLayout (h:ℕ):Layout (RawGuard.Alphabet h) (Alphabet h):=⟨⟨Bank.guard,fun _ _ e=>Bank.guard.inj e⟩,fun _=>Equiv.refl Bool⟩
def weightSlot:RawWeight.Bank→Bank h
  | .raw false=>.guard (.header (.field (RawGuard.nKey h)))
  | .raw true=>.guard (.header (.field (RawGuard.mKey h)))
  | k=>.weight k
def weightBack:Bank h→RawWeight.Bank
  | .guard (.header (.field i))=>.raw (decide (i=RawGuard.mKey h))
  | .weight k=>k
  | _=>.raw false
theorem weight_inverse:Function.LeftInverse (weightBack (h:=h)) weightSlot:=by
  intro k
  cases k with
  | raw b=>cases b <;> simp [weightSlot,weightBack,RawGuard.nKey_ne_mKey]
  | _=>rfl
def weightLayout (h:ℕ):Layout RawWeight.Alphabet (Alphabet h):=
  ⟨⟨weightSlot,weight_inverse.injective⟩,fun _=>Equiv.refl Bool⟩

/-- Index zero is m; all remaining indices are the actual axis sizes.
Raw header index zero N is not duplicated in the expansion slots. -/
def fieldKey (i:Fin (h+1)):Fin (h+2):=⟨i.val+1,by omega⟩
theorem fieldKey_injective :Function.Injective (fieldKey (h:=h)):=by
  intro a b he;apply Fin.ext;have hv:=congrArg Fin.val he;change a.val+1=b.val+1 at hv;omega
def expandSlot :ExpandFields.Bank (h+1)→Bank h
  | .word i=>.guard (.header (.field (fieldKey i))) | k=>.expand k
def expandBack :Bank h→ExpandFields.Bank (h+1)
  | .guard (.header (.field i))=>.word ⟨i.val-1,by omega⟩
  | .expand k=>k
  | _=>.temp .work
theorem expand_inverse:Function.LeftInverse (expandBack (h:=h)) expandSlot:=by
  intro k
  cases k with
  | word i=>congr 1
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
  | .reset=>.load (fun _=>none) (.goto fun _=>.weight (.copy false (.read false)))
  | .weight q=>relocate (weightLayout h) Phase.weight (fun _=>.expand (ExpandFields.phaseAt (h+1) 0)) (RawWeight.machine h q)
  | .expand q=>relocate (expandLayout h) Phase.expand (fun _=>.incidence (.expand .request)) (ExpandFields.machine q)
  | .incidence q=>relocate (incidenceLayout h) Phase.incidence (fun _=>.masks (InitialMasks.phaseAt h 0)) (RawIncidencePrep.machine q)
  | .masks q=>relocate (maskLayout h) Phase.masks (fun _=>.done false) (InitialMasks.machine q)
  | .done _=>.halt

def headerFields (w N m:ℕ) (sizes:Fin h→ℕ):Fin (h+2)→List Bool:=
  Fin.cases (bits w N) (Fin.cases (bits w m) fun i=>bits w (sizes i))
def expandSizes (m:ℕ) (sizes:Fin h→ℕ):Fin (h+1)→ℕ:=Fin.cases m sizes
theorem header_N (w N m:ℕ) (sizes:Fin h→ℕ):headerFields w N m sizes (RawGuard.nKey h)=bits w N:=rfl
theorem header_m (w N m:ℕ) (sizes:Fin h→ℕ):headerFields w N m sizes (RawGuard.mKey h)=bits w m:=rfl
theorem header_expand (w N m:ℕ) (sizes:Fin h→ℕ) (i:Fin (h+1)):
    headerFields w N m sizes (fieldKey i)=bits w (expandSizes m sizes i):=by
  refine Fin.cases ?_ (fun j=>?_) i <;> rfl
theorem expand_axis (m:ℕ) (sizes:Fin h→ℕ) (i:Fin h):expandSizes m sizes (axisIndex i)=sizes i:=rfl

def input (w N m:ℕ) (sizes:Fin h→ℕ) (rs:List SparseRepresentatives.Request):Cfg h:=
  ⟨some (.guard (.header (RawHeader.phaseAt (h+2) 0))),none,fun
    | .guard k=>(RawGuard.input (headerFields w N m sizes) rs).stk k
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
    (sizes:Fin h→ℕ) (rs:List SparseRepresentatives.Request):
    ∃ n≤RawHeader.costFrom (headerFields w N m sizes) 0+1+(2*w+5)+1+SparseFallback.clock w h rs+1,∃ s,
      Ticks (TM2.step machine) n (input w N m sizes rs)
      ⟨some (if m^(2*h)<N then .done true else .reset),some (decide (m^(2*h)<N)),s⟩ ∧
      (∀ k,s (.guard (RawGuard.guardSlot k))=(SparseFallback.final (decide (m^(2*h)<N)) w h N m rs).stk k) ∧
      (∀ i,i≠RawGuard.nKey h→i≠RawGuard.mKey h→s (.guard (.header (.field i)))=headerFields w N m sizes i) ∧
      (∀ j,(∀ k,j≠Bank.guard k)→s j=[]):=by
  obtain ⟨n,hn',z,hr,hz,hExtra⟩:=RawGuard.encoded_raw_branch h w N m hw hn hm hmb hf
    (headerFields w N m sizes) (header_N w N m sizes) (header_m w N m sizes) rs
  obtain ⟨s,hs,hp,hFrame⟩:=halt_to_next (guardLayout h) Phase.guard (fun r=>if r.getD false then .done true else .reset)
    (RawGuard.machine h) machine (fun _=>rfl) hr (b:=input w N m sizes rs)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have eq (k:RawGuard.Bank h):s (.guard k)=z k:=by
    have hh:=congrFun hp k;change List.map id (s (.guard k))=z k at hh;rw [List.map_id] at hh;exact hh
  refine ⟨n,hn',s,?_,fun k=>(eq _).trans (hz k),fun i hi hn=>(eq _).trans (hExtra i hi hn),?_⟩
  · simpa using hs
  · intro j hj;cases j with
    | guard k=>exact False.elim (hj k rfl)
    | _=>exact hFrame _ hj

theorem weightRun (w N m:ℕ) (hw:0<w) (hN:2≤N) (hn:N<2^w) (hl:Nat.log 2 N<2^w) (hm:0<m) (hmb:m<2^w)
    (ha:2*AuxiliaryWeightMachine.num h N<2^w) (hb:AuxiliaryWeightMachine.den h m<2^w)
    (s:Bank h→List Bool) (hs:∀k,s (weightSlot k)=(RawWeight.input w N m).stk k):
    ∃ n≤RawWeight.price w h,∃ t,Ticks (TM2.step machine) n
      ⟨some (.weight (.copy false (.read false))),none,s⟩
      ⟨some (.expand (ExpandFields.phaseAt (h+1) 0)),none,t⟩ ∧
      t (weightSlot (.raw false))=bits w N ∧ t (weightSlot (.raw true))=bits w m ∧
      t (weightSlot (.aux .word))=bits w (Algorithm.auxiliaryWeight h N m) ∧
      (∀ j,(∀ k,j≠weightSlot k)→t j=s j):=by
  obtain ⟨n,hn',z,hr,hzN,hzm,hzW⟩:=RawWeight.encoded h w N m hw hN hn hl hm hmb ha hb
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (weightLayout h) Phase.weight (fun _=>.expand (ExpandFields.phaseAt (h+1) 0))
    (RawWeight.machine h) machine (fun _=>rfl) hr (b:=⟨some (.weight (.copy false (.read false))),none,s⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];exact hs k)
  have eq (k:RawWeight.Bank):t (weightSlot k)=z k:=by
    have hh:=congrFun hp k;change List.map id (t (weightSlot k))=z k at hh;rw [List.map_id] at hh;exact hh
  exact ⟨n,hn',t,ht,(eq _).trans hzN,(eq _).trans hzm,(eq _).trans hzW,hf⟩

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


def smallClock (w N m:ℕ) (sizes:Fin h→ℕ) (rs:List SparseRepresentatives.Request):ℕ:=
  RawHeader.costFrom (headerFields w N m sizes) 0+1+(2*w+5)+1+SparseFallback.clock w h rs+1+
    1+RawWeight.price w h+((h+1)*GuardedExpand.guardedPrice w h m+1)+RawIncidencePrep.clock rs+
    (InitialMasks.cost sizes 0+(2*m+3)+1)+1

theorem encoded_small (w N m:ℕ) (hw:0<w) (hN:2≤N) (hn:N<2^w) (hl:Nat.log 2 N<2^w)
    (hm:0<m) (hmb:m<2^w) (hpow:m^(2*h)<2^w)
    (ha:2*AuxiliaryWeightMachine.num h N<2^w) (hb:AuxiliaryWeightMachine.den h m<2^w)
    (sizes:Fin h→ℕ) (hsize:∀i,sizes i≤N) (hmN:m≤N) (hsmall:N≤m^(2*h))
    (rs:List SparseExpand.Request) (hr:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h):
    ∃ n≤smallClock w N m sizes rs,∃ z,Ticks (TM2.step machine) n (input w N m sizes rs) ⟨none,none,z⟩ ∧
      z (weightSlot (.aux .word))=bits w (Algorithm.auxiliaryWeight h N m) ∧
      z (incidenceSlot (.expand .output))=Recount.recountWire (SparseExpand.decodeRequests rs) ∧
      z (incidenceSlot (.thin .output))=ThinScan.outputWire (SparseExpand.decodeRequests rs) ∧
      (∀ k,z (maskSlot k)=(InitialMasks.output sizes m).stk k):=by
  obtain ⟨ng,hng,g,hg,gP,gExtra,gF⟩:=guardRun w N m hw hn hm hmb hpow sizes rs
  have hnot:¬m^(2*h)<N:=not_lt.mpr hsmall
  simp only [hnot,ite_false,decide_false] at hg gP
  have gN:g (weightSlot (.raw false))=bits w N:=gP .N
  have gM:g (weightSlot (.raw true))=bits w m:=gP (.power (.inl .factor))
  have gRaw:g (incidenceSlot (.expand .stream))=SparseRepresentatives.inputWire rs:=gP (.reps .stream)
  have hreset:Ticks (TM2.step machine) 1 (⟨some .reset,some false,g⟩:Cfg h)
    ⟨some (.weight (.copy false (.read false))),none,g⟩:=ticks_one rfl
  have hW:∀ k,g (weightSlot k)=(RawWeight.input w N m).stk k:=by
    intro k
    cases k with
    | raw side=>cases side <;> first | exact gN | exact gM
    | _=>exact gF _ (by intro j e;cases e)
  obtain ⟨nw,hnw,a,hwrun,aN,aM,aW,aF⟩:=weightRun w N m hw hN hn hl hm hmb ha hb g hW
  let xs:=expandSizes m sizes
  have hxN:∀i,xs i≤N:=by intro i;refine Fin.cases hmN (fun j=>hsize j) i
  have hx:∀i,xs i<2^w:=fun i=>(hxN i).trans_lt hn
  have hExpand:∀ k,a (expandSlot k)=(ExpandFields.input w xs).stk k:=by
    intro k
    cases k with
    | word i=>
      refine Fin.cases ?_ (fun j=>?_) i
      · exact aM
      · have hn0:fieldKey j.succ≠RawGuard.nKey h:=by
          intro he;have hv:=congrArg Fin.val he;change j.val+1+1=0 at hv;omega
        have hm0:fieldKey j.succ≠RawGuard.mKey h:=by
          intro he;have hv:=congrArg Fin.val he;change j.val+1+1=1 at hv;omega
        have hh:=aF (.guard (.header (.field (fieldKey j.succ)))) (fun k hk=>by
          cases k with
          | raw b=>cases b <;> first | exact hn0 (RawHeader.Bank.field.inj (RawGuard.Bank.header.inj (Bank.guard.inj hk))) | exact hm0 (RawHeader.Bank.field.inj (RawGuard.Bank.header.inj (Bank.guard.inj hk)))
          | _=>cases hk)
        exact hh.trans ((gExtra (fieldKey j.succ) hn0 hm0).trans (header_expand w N m sizes j.succ))
    | _=>
      exact (aF _ (fun j e=>by cases j with | raw b=>cases b <;> cases e | _=>cases e)).trans (gF _ (by intro k e;cases e))
  obtain ⟨ne,hne,b,herun,bP,bF⟩:=expansionRun w N m xs hx hsmall hxN a hExpand
  have freshInc:∀ k:RawIncidencePrep.Bank,b (.incidence k)=[]:=by
    intro k
    exact (bF (.incidence k) (fun j e=>by cases j <;> cases e)).trans
      ((aF (.incidence k) (fun j e=>by cases j with | raw b=>cases b <;> cases e | _=>cases e)).trans (gF (.incidence k) (by intro j e;cases e)))
  have hInc:∀ k,b (incidenceSlot k)=(RawIncidencePrep.input rs).stk k:=by
    intro k
    cases k with
    | expand k=>cases k with
      | stream=>
        have hbraw:=bF (.guard (.header .stream)) (fun j e=>by cases j <;> cases e)
        have haraw:=aF (.guard (.header .stream)) (fun j e=>by cases j with | raw b=>cases b <;> cases e | _=>cases e)
        exact hbraw.trans (haraw.trans gRaw)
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
    | axis i=>
      have hh:=cF (.expand (.unary (axisIndex i))) (fun j e=>by cases j with | expand j=>cases j <;> cases e | _=>cases e)
      exact hh.trans (bP (.unary (axisIndex i)))
    | targets=>
      have hh:=cF (.expand (.unary (targetIndex h))) (fun j e=>by cases j with | expand j=>cases j <;> cases e | _=>cases e)
      exact hh.trans (bP (.unary (targetIndex h)))
    | _=>
      exact (cF _ (fun j e=>by cases j with | expand j=>cases j <;> cases e | _=>cases e)).trans
        ((bF _ (fun j e=>by cases j <;> cases e)).trans ((aF _ (fun j e=>by cases j with | raw b=>cases b <;> cases e | _=>cases e)).trans (gF _ (by intro j e;cases e))))
  obtain ⟨z,hmrun,zP,zF⟩:=maskRun sizes m c hMask
  have hstop:Ticks (TM2.step machine) 1 (⟨some (.done false),none,z⟩:Cfg h) ⟨none,none,z⟩:=ticks_one rfl
  refine ⟨ng+1+nw+ne+ni+(InitialMasks.cost sizes 0+(2*m+3)+1)+1,by unfold smallClock;omega,z,
    ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hg hreset) hwrun) herun) hirun) hmrun) hstop,?_,?_,?_,zP⟩
  · have hz:=zF (.weight (.aux .word)) (fun j e=>by cases j <;> cases e)
    have hc:=cF (.weight (.aux .word)) (fun j e=>by cases j with | expand j=>cases j <;> cases e | _=>cases e)
    have hb:=bF (.weight (.aux .word)) (fun j e=>by cases j <;> cases e)
    exact hz.trans (hc.trans (hb.trans aW))
  · exact (zF _ (fun j e=>by cases j <;> cases e)).trans (cP (.expand .output))
  · exact (zF _ (fun j e=>by cases j <;> cases e)).trans (cP (.thin .output))

theorem encoded_large (w N m:ℕ) (hw:0<w) (hn:N<2^w) (hm:0<m) (hmb:m<2^w) (hpow:m^(2*h)<2^w)
    (sizes:Fin h→ℕ) (rs:List SparseRepresentatives.Request) (hlarge:m^(2*h)<N):
    ∃ n≤RawHeader.costFrom (headerFields w N m sizes) 0+1+(2*w+5)+1+SparseFallback.clock w h rs+2,∃ z,
      Ticks (TM2.step machine) n (input w N m sizes rs) ⟨none,some true,z⟩ ∧
      z (.guard (RawGuard.guardSlot (.reps .output)))=(SparseRepresentatives.output rs).stk .output ∧
      (∀ j,(∀ k,j≠Bank.guard k)→z j=[]):=by
  obtain ⟨n,hn',z,hr,hp,_,hf⟩:=guardRun w N m hw hn hm hmb hpow sizes rs
  simp only [hlarge,ite_true,decide_true] at hr hp
  have hstop:Ticks (TM2.step machine) 1 (⟨some (.done true),some true,z⟩:Cfg h) ⟨none,some true,z⟩:=ticks_one rfl
  exact ⟨n+1,by omega,z,ticks_join hr hstop,hp (.reps .output),hf⟩


theorem stack_calls (p:Phase h):stackCalls (machine p)≤2*h+4:=by
  cases p with
  | guard q=>rw [machine,relocate_calls];exact RawGuard.stack_calls h q
  | reset=>simp [machine,stackCalls]
  | weight q=>rw [machine,relocate_calls];exact RawWeight.stack_calls h q
  | expand q=>rw [machine,relocate_calls];exact (ExpandFields.stack_calls q).trans (by omega)
  | incidence q=>rw [machine,relocate_calls];exact (RawIncidencePrep.stack_calls q).trans (by omega)
  | masks q=>rw [machine,relocate_calls];exact (InitialMasks.stack_calls q).trans (by omega)
  | done b=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt h):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (h:ℕ):∃ S,TM1.Supports (tr (@machine h)) S:=by
  have H:TM2.Supports (@machine h) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩
def size (w N m:ℕ) (sizes:Fin h→ℕ) (rs:List SparseRepresentatives.Request):ℕ:=
  RawGuard.size (headerFields w N m sizes) rs
theorem input_bound (w N m:ℕ) (sizes:Fin h→ℕ) (rs:List SparseRepresentatives.Request):
    Bounded (input w N m sizes rs).stk (size w N m sizes rs):=by
  intro k
  cases k with
  | guard k=>exact RawGuard.input_bound (headerFields w N m sizes) rs k
  | _=>simp [input,size]

def smallPrice (h S w m:ℕ):ℕ:=
  RawGuard.price S w h+1+RawWeight.price w h+((h+1)*GuardedExpand.guardedPrice w h m+1)+
    RawIncidencePrep.polynomial S (h*m^(2*h))+(2*(h*m^(2*h))+3*h+(2*m+3)+1)+1
theorem rawIncidence_poly_mono {S T K:ℕ} (h:S≤T):
    RawIncidencePrep.polynomial S K≤RawIncidencePrep.polynomial T K:=by
  unfold RawIncidencePrep.polynomial SparseExpand.polynomial
  dsimp only
  have hh:=Nat.mul_le_mul_right (K+2) h
  have h1:=RawIncidencePrep.polynomial_mono hh
  gcongr
theorem size_sum_bound (sizes:Fin h→ℕ) (M:ℕ) (hs:∀i,sizes i≤M):
    (List.ofFn sizes).sum≤h*M:=by
  have hsum (xs:List ℕ) (hh:∀ x∈xs,x≤M):xs.sum≤xs.length*M:=by
    induction xs with
    | nil=>simp
    | cons x xs ih=>
      have hx:=hh x (by simp)
      have ht:=ih (fun y hy=>hh y (by simp [hy]))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul];omega
  have hq:=hsum (List.ofFn sizes) (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hs i)
  simpa using hq
theorem small_clock_bound (w N m:ℕ) (sizes:Fin h→ℕ) (hsize:∀ i,sizes i≤N) (hsmall:N≤m^(2*h))
    (rs:List SparseRepresentatives.Request) (hr:∀ r∈rs,∀ c∈r,∀ b∈c,value b≤h*N):
    smallClock w N m sizes rs≤smallPrice h (size w N m sizes rs) w m:=by
  have hHeader:=RawHeader.header_cost (headerFields w N m sizes)
  have hsizeSum:=size_sum_bound sizes (m^(2*h)) (fun i=>(hsize i).trans hsmall)
  have hInc:=RawIncidencePrep.clock_bound rs (h*m^(2*h)) (fun r hr' c hc b hb=>(hr r hr' c hc b hb).trans (Nat.mul_le_mul_left h hsmall))
  have hWire:(SparseRepresentatives.inputWire rs).length≤size w N m sizes rs:=by unfold size RawGuard.size;omega
  have hInc2:=rawIncidence_poly_mono (K:=h*m^(2*h)) hWire
  unfold size RawGuard.size at hInc2
  unfold smallClock smallPrice RawGuard.price size RawGuard.size SparseFallback.clock
  rw [InitialMasks.cost_eq]
  omega

def ordinaryClock (h S w m:ℕ):ℕ:=
  let n:=smallPrice h S w m
  n*(1+(2*h+4)*(2*(S+(2*h+4)*n)+3))

theorem encoded_small_one_tape (w N m:ℕ) (hw:0<w) (hN:2≤N) (hn:N<2^w) (hl:Nat.log 2 N<2^w)
    (hm:0<m) (hmb:m<2^w) (hpow:m^(2*h)<2^w)
    (ha:2*AuxiliaryWeightMachine.num h N<2^w) (hb:AuxiliaryWeightMachine.den h m<2^w)
    (sizes:Fin h→ℕ) (hsize:∀i,sizes i≤N) (hmN:m≤N) (hsmall:N≤m^(2*h))
    (rs:List SparseExpand.Request) (hr:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h)
    (hrank:∀ r∈rs,∀ c∈r,∀ b∈c,value b≤h*N):
    ∃ z:TapeCfg (Alphabet h) (Phase h) Register,∃ t≤ordinaryClock h (size w N m sizes rs) w m,∃ stk,
      TrCfg (⟨none,none,stk⟩:Cfg h) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (size w N m sizes rs) (input w N m sizes rs)) z ∧
      stk (weightSlot (.aux .word))=bits w (Algorithm.auxiliaryWeight h N m) ∧
      stk (incidenceSlot (.expand .output))=Recount.recountWire (SparseExpand.decodeRequests rs) ∧
      stk (incidenceSlot (.thin .output))=ThinScan.outputWire (SparseExpand.decodeRequests rs) ∧
      (∀ k,stk (maskSlot k)=(InitialMasks.output sizes m).stk k):=by
  obtain ⟨n,hn',s,hT,hW,hO,hR,hM⟩:=encoded_small w N m hw hN hn hl hm hmb hpow ha hb sizes hsize hmN hsmall rs hr
  have hBound:=input_bound w N m sizes rs
  have hN':n≤smallPrice h (size w N m sizes rs) w m:=hn'.trans (small_clock_bound w N m sizes hsize hsmall rs hrank)
  obtain ⟨z,t,ht,hrel,hRun⟩:=translate_run machine hT (packedTape_related _ _ hBound) _ (2*h+4) hBound stack_calls
  refine ⟨z,t,ht.trans ?_,s,hrel,hRun,hW,hO,hR,hM⟩
  dsimp [ordinaryClock]
  rw [Nat.mul_comm n (2*h+4)]
  gcongr


theorem request_count_le (rs:List SparseRepresentatives.Request):
    rs.length≤(SparseRepresentatives.inputWire rs).length:=by
  induction rs with
  | nil=>simp [SparseRepresentatives.inputWire]
  | cons a as ih=>
    have he:(SparseRepresentatives.inputWire (a::as)).length=
        1+(SparseRepresentatives.requestWire a).length+(SparseRepresentatives.inputWire as).length:=by
      simp [SparseRepresentatives.inputWire,List.length_flatMap];omega
    rw [List.length_cons,he];omega
theorem width_le_size (w N m:ℕ) (sizes:Fin h→ℕ) (rs:List SparseRepresentatives.Request):
    w≤size w N m sizes rs:=by
  have hp:=RawHeader.pending_step (headerFields w N m sizes) 0 (by omega)
  have he:RawHeader.wireFrom (headerFields w N m sizes) 0=
    FieldParse.wire (bits w N)++RawHeader.wireFrom (headerFields w N m sizes) 1:=by
    rw [RawHeader.wireFrom,hp];rfl
  unfold size RawGuard.size
  rw [he]
  simp [FieldParse.wire,bits_length]
  omega
theorem smallPrice_mono {S w m w' m':ℕ} (hw:w≤w') (hm:m≤m'):
    smallPrice h S w m≤smallPrice h S w' m':=by
  unfold smallPrice RawGuard.price RawWeight.price AuxiliaryWeightBinary.price AuxiliaryWeightMachine.polyClock
    FixedPower.clock FixedPower.roundClock RatioLog.hitClock GuardedExpand.guardedPrice GuardedExpand.price
    RawIncidencePrep.polynomial SparseExpand.polynomial ThinScan.polynomial ThinScan.candidateLimit
  dsimp only
  gcongr

def bitClock (h S:ℕ):ℕ:=ordinaryClock h S S S
theorem ordinaryClock_mono (S:ℕ) {w m w' m':ℕ} (hw:w≤w') (hm:m≤m'):
    ordinaryClock h S w m≤ordinaryClock h S w' m':=by
  have hp:=smallPrice_mono (h:=h) (S:=S) hw hm
  dsimp [ordinaryClock]
  gcongr

theorem encoded_small_bit_time (w N:ℕ) (hw:0<w) (hN:2≤N) (hn:N<2^w) (hl:Nat.log 2 N<2^w)
    (rs:List SparseExpand.Request) (hm:0<rs.length) (hmb:rs.length<2^w) (hpow:rs.length^(2*h)<2^w)
    (ha:2*AuxiliaryWeightMachine.num h N<2^w) (hb:AuxiliaryWeightMachine.den h rs.length<2^w)
    (sizes:Fin h→ℕ) (hsize:∀i,sizes i≤N) (hmN:rs.length≤N) (hsmall:N≤rs.length^(2*h))
    (hr:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h)
    (hrank:∀ r∈rs,∀ c∈r,∀ b∈c,value b≤h*N):
    let S:=size w N rs.length sizes rs
    ∃ z:TapeCfg (Alphabet h) (Phase h) Register,∃ t≤bitClock h S,∃ stk,
      TrCfg (⟨none,none,stk⟩:Cfg h) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape S (input w N rs.length sizes rs)) z ∧
      stk (weightSlot (.aux .word))=bits w (Algorithm.auxiliaryWeight h N rs.length) ∧
      stk (incidenceSlot (.expand .output))=Recount.recountWire (SparseExpand.decodeRequests rs) ∧
      stk (incidenceSlot (.thin .output))=ThinScan.outputWire (SparseExpand.decodeRequests rs) ∧
      (∀ k,stk (maskSlot k)=(InitialMasks.output sizes rs.length).stk k):=by
  intro S
  obtain ⟨z,t,ht,s,hrel,hT,hW,hO,hR,hM⟩:=encoded_small_one_tape w N rs.length hw hN hn hl hm hmb hpow ha hb sizes hsize hmN hsmall rs hr hrank
  have hwS:=width_le_size w N rs.length sizes rs
  have hmS:rs.length≤S:=by
    unfold S size RawGuard.size
    have hq:=request_count_le rs
    omega
  exact ⟨z,t,ht.trans (ordinaryClock_mono (h:=h) S hwS hmS),s,hrel,hT,hW,hO,hR,hM⟩

def largePrice (h S:ℕ):ℕ:=RawGuard.price S S h+1
def largeBitClock (h S:ℕ):ℕ:=
  let n:=largePrice h S
  n*(1+(2*h+4)*(2*(S+(2*h+4)*n)+3))
theorem encoded_large_bit_time (w N:ℕ) (hw:0<w) (hn:N<2^w)
    (rs:List SparseRepresentatives.Request) (hm:0<rs.length) (hmb:rs.length<2^w)
    (hpow:rs.length^(2*h)<2^w) (sizes:Fin h→ℕ) (hlarge:rs.length^(2*h)<N):
    let S:=size w N rs.length sizes rs
    ∃ z:TapeCfg (Alphabet h) (Phase h) Register,∃ t≤largeBitClock h S,∃ stk,
      TrCfg (⟨none,some true,stk⟩:Cfg h) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape S (input w N rs.length sizes rs)) z ∧
      stk (.guard (RawGuard.guardSlot (.reps .output)))=(SparseRepresentatives.output rs).stk .output ∧
      (∀ j,(∀ k,j≠Bank.guard k)→stk j=[]):=by
  intro S
  obtain ⟨n,hn',s,hT,hP,hF⟩:=encoded_large w N rs.length hw hn hm hmb hpow sizes rs hlarge
  have hB:=input_bound w N rs.length sizes rs
  have hHeader:=RawHeader.header_cost (headerFields w N rs.length sizes)
  have hN':n≤RawGuard.price S w h+1:=by unfold S size RawGuard.size RawGuard.price;unfold SparseFallback.clock at hn';omega
  have hW:w≤S:=width_le_size w N rs.length sizes rs
  have hPrice:RawGuard.price S w h+1≤largePrice h S:=by
    unfold largePrice RawGuard.price FixedPower.clock FixedPower.roundClock
    gcongr
  have hC:=hN'.trans hPrice
  obtain ⟨z,t,ht,hrel,hRun⟩:=translate_run machine hT (packedTape_related _ _ hB) _ (2*h+4) hB stack_calls
  refine ⟨z,t,ht.trans ?_,s,hrel,hRun,hP,hF⟩
  dsimp [largeBitClock]
  rw [Nat.mul_comm n (2*h+4)]
  gcongr

end SharpSparseBases.Algorithm.Binary.RawSmallPrep
