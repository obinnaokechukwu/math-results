module
public import SharpSparseBases.AlgorithmMachineAuxiliaryHeaderClock
public import SharpSparseBases.AlgorithmMachineAdaptiveAllInputTM2
import Mathlib.Tactic
/-! Actual sizes-only source ingress, paid header generation and scratch
drain, followed by the same original rational adaptive host on a shared
physical stream owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryIngress
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
variable {d:ℕ} {X G:Type} [DecidableEq X]
abbrev HBank:=AuxiliaryHeader.Bank (d+2)
abbrev HostBank:=AdaptiveRationalHost.Bank d X
abbrev Bank:=HBank (d:=d) ⊕ HostBank (d:=d) (X:=X)
abbrev Alphabet (_:Bank (d:=d) (X:=X)):Type:=Bool
abbrev Reg:=Option Bool
def streamKey (d:ℕ):HBank (d:=d):=.header .stream
def keep :HBank (d:=d)→Bool
  | .header .stream=>true
  | _=>false
abbrev IngressPhase (d:ℕ):Type:=FramedPark.Phase (HBank (d:=d)) (AuxiliaryHeader.Phase (d+2)) (keep (d:=d))
inductive Phase (d:ℕ) (G:Type) | ingress (p:IngressPhase d) | host (p:AdaptiveRationalHost.Phase d G) | done
instance : Inhabited (Phase d G):=⟨.done⟩
abbrev Stmt:=TM2.Stmt (Alphabet (d:=d) (X:=X)) (Phase d G) Reg
abbrev Cfg:=TM2.Cfg (Alphabet (d:=d) (X:=X)) (Phase d G) Reg
def headerLayout (d:ℕ) (X:Type):Layout (AuxiliaryHeader.Alphabet (d+2)) (Alphabet (d:=d) (X:=X)):=
  ⟨⟨Sum.inl,fun _ _ e=>Sum.inl.inj e⟩,fun _=>Equiv.refl Bool⟩
def rawStream (d:ℕ) (X:Type):HostBank (d:=d) (X:=X):=.inl (.ready (.raw (.guard (.header .stream))))
def hostSlot (k:HostBank (d:=d) (X:=X)):Bank (d:=d) (X:=X):=
  if k=rawStream d X then .inl (streamKey d) else .inr k
theorem host_inj:Function.Injective (hostSlot (d:=d) (X:=X)):=by
  intro a b e
  by_cases ha:a=rawStream d X <;> by_cases hb:b=rawStream d X
  · exact ha.trans hb.symm
  all_goals simp only [hostSlot,ha,hb,ite_true,ite_false] at e
  · cases e
  · cases e
  · exact Sum.inr.inj e
def hostLayout (d:ℕ) (X:Type) [DecidableEq X]:Layout (AdaptiveRationalHost.Alphabet d X) (Alphabet (d:=d) (X:=X)):=
  ⟨⟨hostSlot,host_inj⟩,fun _=>Equiv.refl Bool⟩
def idLayout (d:ℕ) (X:Type):Layout (Alphabet (d:=d) (X:=X)) (Alphabet (d:=d) (X:=X)):=
  ⟨⟨id,fun _ _ e=>e⟩,fun _=>Equiv.refl Bool⟩
def hostStart (d:ℕ) (G:Type):AdaptiveRationalHost.Phase d G:=
  .raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0)))))
noncomputable def ingressMachine (d:ℕ) (X:Type):IngressPhase d→TM2.Stmt (Alphabet (d:=d) (X:=X)) (IngressPhase d) Reg:=
  FramedPark.machine (headerLayout d X) AuxiliaryHeader.machine keep
noncomputable def machine (save:X) (gen:Bool→G→TM2.Stmt (AdaptiveRationalHost.Alphabet d X) G Reg)
    (start:Bool→G):Phase d G→Stmt (d:=d) (X:=X) (G:=G)
  | .ingress p=>relocate (idLayout d X) Phase.ingress (fun _=>.host (hostStart d G)) (ingressMachine d X p)
  | .host p=>relocate (hostLayout d X) Phase.host (fun _=>.done) (AdaptiveRationalHost.machine save gen start p)
  | .done=>.halt
def input (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (tail:List Bool):Cfg (d:=d) (X:=X) (G:=G):=
  ⟨some (.ingress (.run (.header (RawHeader.phaseAt (d+2+2) 0)))),none,fun
    | .inl k=>(AuxiliaryHeader.input w N m sizes tail).stk k
    | .inr _=>[]⟩
def inputSize (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (tail:List Bool):ℕ:=
  (RawHeader.wireFrom (RawSmallPrep.headerFields w N m sizes) 0).length+tail.length
omit [DecidableEq X] in
theorem input_bound (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (tail:List Bool):
    Bounded (input (X:=X) (G:=G) w N m sizes tail).stk (inputSize w N m sizes tail):=by
  intro k;cases k with
  | inl k=>cases k with
    | header k=>exact RawHeader.input_bound (RawSmallPrep.headerFields w N m sizes) tail k
    | _=>exact Nat.zero_le _
  | inr k=>exact Nat.zero_le _
theorem input_blank (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (tail:List Bool)
    (k:HBank (d:=d)) (hk:keep k=false):(AuxiliaryHeader.input w N m sizes tail).stk k=[]:=by
  cases k with
  | header k=>cases k with | stream=>simp [keep] at hk | _=>rfl
  | _=>rfl
theorem raw_input_only (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction)
    (rs:List SparseRepresentatives.Request) (k:HostBank (d:=d) (X:=X)):
    (AdaptiveRationalHost.rawOwners (RawRationalGlobal.input w N m sizes fr rs).stk) k=
      if k=rawStream d X then RawHeader.wireFrom (RawRationalReady.headerFields w N m sizes fr) 0++
        SparseRepresentatives.inputWire rs else []:=by
  cases k with
  | inr k=>rfl
  | inl k=>cases k with
    | ready k=>cases k with
      | raw k=>cases k with
        | guard k=>cases k with
          | header k=>cases k <;> rfl
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl
theorem stack_calls (save:X) (gen:Bool→G→TM2.Stmt (AdaptiveRationalHost.Alphabet d X) G Reg)
    (start:Bool→G) (calls:ℕ) (hc:∀side q,stackCalls (gen side q)≤calls) (p:Phase d G):
    stackCalls (machine save gen start p)≤AdaptiveRationalHost.callBound d calls+1:=by
  cases p with
  | ingress p=>rw [machine,relocate_calls];exact (FramedPark.stack_calls _ _ _ _ AuxiliaryHeader.stack_calls p).trans (by unfold AdaptiveRationalHost.callBound;omega)
  | host p=>rw [machine,relocate_calls];exact (AdaptiveRationalHost.stack_calls save gen start calls hc p).trans (by omega)
  | done=>simp [machine,stackCalls]
def ingressPrice (d L w:ℕ):ℕ:=FramedPark.price (HBank (d:=d)) L (AuxiliaryHeader.price (d+2) w) (2*(d+2)+4)

theorem encoded_attach (save:X) (gen:Bool→G→TM2.Stmt (AdaptiveRationalHost.Alphabet d X) G Reg)
    (start:Bool→G) (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (rs:List SparseRepresentatives.Request)
    (hw:0<w) (hN:2≤N) (hn:N<2^w) (hl:Nat.log 2 N<2^w) (hm:0<m) (hmb:m<2^w)
    (ha:2*AuxiliaryWeightMachine.num (d+2) N<2^w) (hb:AuxiliaryWeightMachine.den (d+2) m<2^w)
    (n:ℕ) (v:Reg) (z:HostBank (d:=d) (X:=X)→List Bool)
    (hHost:Ticks (TM2.step (AdaptiveRationalHost.machine save gen start)) n
      (AdaptiveRationalHost.cfg (some (hostStart d G)) none
        (AdaptiveRationalHost.rawOwners (RawRationalGlobal.input w N m sizes (AuxiliaryHeader.fractions (d+2) N m) rs).stk))
      (AdaptiveRationalHost.cfg none v z)):
    ∃ t ≤ ingressPrice d (inputSize w N m sizes (SparseRepresentatives.inputWire rs)) w+n+1,∃s,
      Ticks (TM2.step (machine save gen start)) t (input w N m sizes (SparseRepresentatives.inputWire rs)) ⟨none,v,s⟩ ∧
      project (hostLayout d X) s=z ∧
      (∀j,(∀k,j≠hostSlot k)→s j=[]):=by
  let tail:=SparseRepresentatives.inputWire rs
  let a:Bank (d:=d) (X:=X)→List Bool:=(input (X:=X) (G:=G) w N m sizes tail).stk
  let out:=RawHeader.wireFrom (RawRationalReady.headerFields w N m sizes (AuxiliaryHeader.fractions (d+2) N m)) 0++tail
  let s1:=Function.update a (.inl (streamKey d)) out
  let L:=inputSize w N m sizes tail
  obtain ⟨t,ht,sRaw,hIn,hOut⟩:=AuxiliaryHeader.encoded w N m sizes tail hw hN hn hl hm hmb ha hb
  have hP:project (headerLayout d X) a=(AuxiliaryHeader.input w N m sizes tail).stk:=by
    funext k;change List.map id _=_;rw [List.map_id];rfl
  have hL:Bounded (AuxiliaryHeader.input w N m sizes tail).stk L:=by
    intro k
    have H:=input_bound (X:=X) (G:=G) w N m sizes tail (.inl k);exact H
  obtain ⟨m1,hm1,hPark⟩:=FramedPark.encoded (headerLayout d X) (fun _=>rfl)
    AuxiliaryHeader.machine keep (.header (RawHeader.phaseAt (d+2+2) 0)) a _ sRaw none t L (2*(d+2)+4)
    (streamKey d) out hP hL AuxiliaryHeader.stack_calls hIn rfl hOut
    (by intro k hk hne;cases k with | header k=>cases k <;> simp [keep,streamKey] at hk hne | _=>simp [keep] at hk)
    (input_blank w N m sizes tail)
  obtain ⟨s2,h2,hP2,_⟩:=halt_to_next (idLayout d X) Phase.ingress (fun _=>.host (hostStart d G))
    (ingressMachine d X) (machine save gen start) (fun _=>rfl) hPark
    (b:=input w N m sizes tail) ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have he:s2=s1:=by funext k;have H:=congrFun hP2 k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  rw [he] at h2
  have hHostProj:project (hostLayout d X) s1=(AdaptiveRationalHost.rawOwners
      (RawRationalGlobal.input w N m sizes (AuxiliaryHeader.fractions (d+2) N m) rs).stk):=by
    funext k;change List.map id _=_;rw [List.map_id,raw_input_only]
    by_cases hk:k=rawStream d X
    · subst k;change s1 (.inl (streamKey d))=out;exact Function.update_self ..
    · simp only [hk,ite_false]
      change s1 (hostSlot k)=[]
      have he:hostSlot k=.inr k:=by simp only [hostSlot,hk,ite_false]
      rw [he]
      exact Function.update_of_ne (by intro e;cases e) ..
  obtain ⟨s3,h3,hP3,hF3⟩:=halt_to_next (hostLayout d X) Phase.host (fun _=>.done)
    (AdaptiveRationalHost.machine save gen start) (machine save gen start) (fun _=>rfl) hHost
    (b:=⟨some (.host (hostStart d G)),none,s1⟩) ⟨rfl,rfl,hHostProj⟩
  have h4:TM2.step (machine save gen start) (⟨some .done,v,s3⟩:Cfg (d:=d) (X:=X) (G:=G))=some ⟨none,v,s3⟩:=rfl
  refine ⟨m1+n+1,?_,s3,ticks_join (ticks_join h2 h3) (ticks_one h4),hP3,?_⟩
  · have hm:FramedPark.price (HBank (d:=d)) L t (2*(d+2)+4) ≤ ingressPrice d L w:=by
      unfold ingressPrice FramedPark.price
      gcongr
    change m1+n+1 ≤ ingressPrice d L w+n+1
    exact Nat.add_le_add_right (Nat.add_le_add_right (hm1.trans hm) n) 1
  · intro j hj
    have H:=hF3 j hj
    rw [H]
    change Function.update a (.inl (streamKey d)) out j=[]
    have hne:j≠.inl (streamKey d):=fun e=>hj (rawStream d X) (e.trans (by simp [hostSlot]))
    rw [Function.update_of_ne hne]
    cases j with
    | inr k=>rfl
    | inl k=>
      exact input_blank w N m sizes tail k (by cases k with
        | header k=>cases k with | stream=>exact False.elim (hne rfl) | _=>rfl
        | _=>rfl)
end SharpSparseBases.Algorithm.Binary.AuxiliaryIngress
