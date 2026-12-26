module
public import SharpSparseBases.AlgorithmMachinePrefixSelectSource

/-! Generic actual source-producer/physical-prefix controller.
The producer is a real fixed finite-stack transition function, not a
coefficient or candidate oracle. Every transition of the controller is
defined. The composition theorem requires actual producer execution and
an exact projection/frame interface proof; the full manuscript source
claim is not obtained until instantiated with that producer. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixController
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000

inductive Bank (B:Type) | select (b:PrefixSelect.Bank) | producer (b:B)
  | remaining | copySaved | copyReverse
deriving DecidableEq, Repr, Fintype
abbrev Alphabet {B:Type} (_:Bank B):=Bool
abbrev Register:=Option Bool
inductive Phase (P:Type) | next | copy (p:CopyWord.Phase) | producer (p:P)
  | reset | select (p:PrefixSelect.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg (B P:Type):=TM2.Cfg (@Alphabet B) (Phase P) Register
abbrev Stmt (B P:Type):=TM2.Stmt (@Alphabet B) (Phase P) Register
abbrev ProducerLayout (B:Type):=Layout (fun _:B=>Bool) (@Alphabet B)
def selectLayout (B:Type):Layout PrefixSelect.Alphabet (@Alphabet B):=
  ⟨⟨Bank.select,fun _ _ h=>Bank.select.inj h⟩,fun _=>Equiv.refl Bool⟩
def copySlot {B:Type} (dest:Bank B):CopyWord.Bank→Bank B
  | .source=>.remaining | .saved=>.copySaved | .reverseCopy=>.copyReverse | .forwardCopy=>dest
def copyLayout {B:Type} (dest:Bank B)
    (h:dest≠.remaining ∧ dest≠.copySaved ∧ dest≠.copyReverse):Layout CopyWord.Alphabet (@Alphabet B):=
  ⟨⟨copySlot dest,by
    intro a b e
    cases a <;> cases b <;> simp_all [copySlot,Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2]⟩,
    fun _=>Equiv.refl Bool⟩

def machine {B P:Type} (lay:ProducerLayout B) (dest:Bank B)
    (hd:dest≠.remaining ∧ dest≠.copySaved ∧ dest≠.copyReverse)
    (producer:P→TM2.Stmt (fun _:B=>Bool) P Register) (start:P):Phase P→Stmt B P
  | .next=>.pop .remaining (fun _ x=>x) (.branch Option.isSome
      (.goto fun _=>.copy (.read false)) (.goto fun _=>.done))
  | .copy p=>relocate (copyLayout dest hd) Phase.copy (fun _=>.producer start) (CopyWord.machine p)
  | .producer p=>relocate lay Phase.producer (fun _=>.reset) (producer p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.select (.argmax (.next false false)))
  | .select p=>relocate (selectLayout B) Phase.select (fun _=>.next) (PrefixSelect.machine p)
  | .done=>.halt
def active {B P:Type} (p:Phase P) (r:Register) (s:∀ k:Bank B,List (Alphabet k)):Cfg B P:=⟨some p,r,s⟩

section
variable {B P:Type} [DecidableEq B]
  (lay:ProducerLayout B) (dest:Bank B)
  (hd:dest≠.remaining ∧ dest≠.copySaved ∧ dest≠.copyReverse)
  (producer:P→TM2.Stmt (fun _:B=>Bool) P Register) (start:P)
omit [DecidableEq B] in
theorem stack_calls (L:ℕ) (hL:4≤L) (hp:∀ p,stackCalls (producer p)≤L) (p:Phase P):
    stackCalls (machine lay dest hd producer start p)≤L:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by omega)
  | producer p=>rw [machine,relocate_calls];exact hp p
  | select p=>rw [machine,relocate_calls];exact (PrefixSelect.stack_calls p).trans hL
  | next=>change 1≤L;omega
  | reset=>change 0≤L;omega
  | done=>change 0≤L;omega

def afterHeader (s:∀ k:Bank B,List (Alphabet k)) (rest:List Bool):∀ k:Bank B,List (Alphabet k):=
  Function.update s .remaining rest
def afterCopy (dest:Bank B) (s:∀ k:Bank B,List (Alphabet k)) (rest:List Bool):∀ k:Bank B,List (Alphabet k):=
  Function.update (afterHeader s rest) dest rest

set_option linter.unusedSimpArgs false in
theorem header (s:∀ k:Bank B,List (Alphabet k)) (rest:List Bool) (r:Register)
    (h:s .remaining=false::rest):
    TM2.step (machine lay dest hd producer start) (active .next r s)=
      some (active (.copy (.read false)) (some false) (afterHeader s rest)) := by
  simp [machine,TM2.step,TM2.stepAux,active,afterHeader,h]

theorem copy_remaining (s:∀ k:Bank B,List (Alphabet k)) (rest:List Bool)
    (h:s .remaining=false::rest) (hs:s .copySaved=[]) (hr:s .copyReverse=[]) (hdest:s dest=[]) (r:Register):
    Ticks (TM2.step (machine lay dest hd producer start)) (3*rest.length+5)
      (active .next r s) (active (.producer start) none (afterCopy dest s rest)) := by
  have hh:=header lay dest hd producer start s rest r h
  let a:=afterHeader s rest
  have hrel:Related (copyLayout dest hd) Phase.copy (fun _=>.producer start)
      (CopyWord.cfg (some (.read false)) (some false) rest [] [] [])
      (active (.copy (.read false)) (some false) a) := by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (a (copySlot dest k)).map id=CopyWord.owners rest [] [] [] k
    simp only [List.map_id_fun,id_eq]
    cases k with
    | source=>simp [a,afterHeader,copySlot,CopyWord.owners]
    | saved=>simpa [a,afterHeader,copySlot,CopyWord.owners] using hs
    | reverseCopy=>simpa [a,afterHeader,copySlot,CopyWord.owners] using hr
    | forwardCopy=>simpa [a,afterHeader,copySlot,CopyWord.owners,hd.1] using hdest
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (copyLayout dest hd) Phase.copy (fun _=>.producer start)
    CopyWord.machine (machine lay dest hd producer start) (fun _=>rfl)
    (CopyWord.encoded_forward_copy rest (some false)) hrel
  have he:u=afterCopy dest s rest:=by
    funext k
    by_cases hk:∃ b,k=copySlot dest b
    · obtain ⟨b,rfl⟩:=hk
      have h:=congrFun hp b
      change (u (copySlot dest b)).map id=CopyWord.owners rest [] [] rest b at h
      simp only [List.map_id_fun,id_eq] at h
      cases b with
      | source=>simpa [afterCopy,afterHeader,copySlot,CopyWord.owners,Ne.symm hd.1] using h
      | saved=>simpa [afterCopy,afterHeader,copySlot,CopyWord.owners,Ne.symm hd.2.1,hs] using h
      | reverseCopy=>simpa [afterCopy,afterHeader,copySlot,CopyWord.owners,Ne.symm hd.2.2,hr] using h
      | forwardCopy=>simpa [afterCopy,copySlot,CopyWord.owners] using h
    · rw [hf _ (fun b e=>hk ⟨b,e⟩)]
      have hne:k≠dest:=fun e=>hk ⟨.forwardCopy,e⟩
      rw [afterCopy,Function.update_of_ne hne]
      rfl
  rw [he] at hu
  rw [show 3*rest.length+5=1+(3*rest.length+4) by omega]
  exact ticks_join (ticks_one hh) hu

theorem producer_stage (s:∀ k:Bank B,List (Alphabet k)) (a b:TM2.Cfg (fun _:B=>Bool) P Register)
    (n:ℕ) (ha:Related lay Phase.producer (fun _=>.reset) a (active (.producer start) none s))
    (ht:Ticks (TM2.step producer) n a b) (hb:b.l=none):
    ∃ u,Ticks (TM2.step (machine lay dest hd producer start)) n (active (.producer start) none s)
      (active .reset b.var u) ∧ project lay u=b.stk ∧
      (∀ j,(∀ k,j≠lay.slot k)→u j=s j) := by
  cases b with
  | mk q v t=>
    change q=none at hb
    subst q
    exact halt_to_next lay Phase.producer (fun _=>.reset) producer
      (machine lay dest hd producer start) (fun _=>rfl) ht ha

theorem select_stage (s:∀ k:Bank B,List (Alphabet k)) (w:ℕ) (ds:List ℕ) (L:ℕ)
    (cs:List RawArgmax.Candidate) (pre:List ℕ) (c:RawArgmax.Candidate) (j:ℕ)
    (r:Register) (hproj:project (selectLayout B) s=(PrefixSelect.input w ds cs pre).stk)
    (hc:∀ a∈cs,a.valid w ds ∧ a.guard w ds ∧ a.token.length≤L)
    (hb:(RawArgmax.scan ds false none cs).2=some c) (ht:c.token=List.replicate j false):
    let free:=(RawArgmax.scan ds false none cs).1
    ∃ n≤PrefixSelect.price w ds L cs pre j+1,∃ u,
      Ticks (TM2.step (machine lay dest hd producer start)) n (active .reset r s) (active .next none u) ∧
      project (selectLayout B) u=(PrefixSelect.output free w ds (pre++[j])).stk ∧
      (∀ i,(∀ k,i≠(selectLayout B).slot k)→u i=s i) := by
  intro free
  have hreset:TM2.step (machine lay dest hd producer start) (active .reset r s)=
      some (active (.select (.argmax (.next false false))) none s):=rfl
  have hrel:Related (selectLayout B) (@Phase.select P) (fun _=> @Phase.next P)
      (PrefixSelect.input w ds cs pre) (active (.select (.argmax (.next false false))) none s):=
    ⟨rfl,rfl,hproj⟩
  obtain ⟨n,hn,h⟩:=PrefixSelect.encoded w ds L cs pre c j hc hb ht
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (selectLayout B) Phase.select (fun _=>.next)
    PrefixSelect.machine (machine lay dest hd producer start) (fun _=>rfl) h hrel
  exact ⟨1+n,by omega,u,ticks_join (ticks_one hreset) hu,hp,hf⟩
/-- One actual source prefix round. The only producer premise is
    its concrete finite-stack execution and exact physical handoff;
    the caller must discharge it with the literal source producer. -/
theorem round (s:∀ k:Bank B,List (Alphabet k)) (rest:List Bool) (r:Register)
    (h:s .remaining=false::rest) (hs:s .copySaved=[]) (hr:s .copyReverse=[]) (hdest:s dest=[])
    (hkeep:∀ q,(lay.slot q)≠.remaining)
    (a b:TM2.Cfg (fun _:B=>Bool) P Register) (p:ℕ)
    (ha:Related lay Phase.producer (fun _=>.reset) a (active (.producer start) none (afterCopy dest s rest)))
    (hp:Ticks (TM2.step producer) p a b) (hb:b.l=none)
    (w:ℕ) (ds:List ℕ) (L:ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ)
    (c:RawArgmax.Candidate) (j:ℕ)
    (hLink:∀ v,project lay v=b.stk→
      (∀ k,(∀ q,k≠lay.slot q)→v k=afterCopy dest s rest k)→
      project (selectLayout B) v=(PrefixSelect.input w ds cs pre).stk)
    (hc:∀ a∈cs,a.valid w ds ∧ a.guard w ds ∧ a.token.length≤L)
    (hcBest:(RawArgmax.scan ds false none cs).2=some c) (ht:c.token=List.replicate j false):
    let free:=(RawArgmax.scan ds false none cs).1
    ∃ n≤3*rest.length+6+p+PrefixSelect.price w ds L cs pre j,∃ u,
      Ticks (TM2.step (machine lay dest hd producer start)) n (active .next r s) (active .next none u) ∧
      project (selectLayout B) u=(PrefixSelect.output free w ds (pre++[j])).stk ∧ u .remaining=rest := by
  intro free
  have h₁:=copy_remaining lay dest hd producer start s rest h hs hr hdest r
  obtain ⟨v,hv,hp',hf⟩:=producer_stage lay dest hd producer start (afterCopy dest s rest) a b p ha hp hb
  obtain ⟨n,hn,u,hu,hproj,hframe⟩:=select_stage lay dest hd producer start v w ds L cs pre c j b.var
    (hLink v hp' hf) hc hcBest ht
  have hremain:v .remaining=rest:=by
    rw [hf _ (fun q e=>hkeep q e.symm)]
    unfold afterCopy afterHeader
    rw [Function.update_of_ne (Ne.symm hd.1),Function.update_self]
  have huRemain:u .remaining=rest:=by
    rw [hframe _ (by intro q e;cases e)]
    exact hremain
  exact ⟨3*rest.length+5+p+n,by omega,u,ticks_join (ticks_join h₁ hv) hu,hproj,huRemain⟩

set_option linter.unusedSimpArgs false in
theorem finish (s:∀ k:Bank B,List (Alphabet k)) (r:Register) (h:s .remaining=[]):
    Ticks (TM2.step (machine lay dest hd producer start)) 2 (active .next r s) ⟨none,none,s⟩ := by
  have h₁:TM2.step (machine lay dest hd producer start) (active .next r s)=some (active .done none s):=by
    simp [machine,active,TM2.step,TM2.stepAux,h]
  exact Ticks.cons h₁ (ticks_one (by rfl))

/-- The reusable physical loop. The invariant must be an actual source
    invariant. For every remaining step the premise supplies a real
    round proof (not a price-only abstract operation). -/
theorem execute_rounds (I:ℕ→(Bank B→List Bool)→Prop) (bound:ℕ→ℕ)
    (k:ℕ) (s:Bank B→List Bool) (r:Register)
    (hi:I k s) (hrem:∀ k s,I k s→s .remaining=List.replicate k false)
    (hstep:∀ k s r,I (k+1) s→∃ n≤bound k,∃ u,
      Ticks (TM2.step (machine lay dest hd producer start)) n (active .next r s) (active .next none u) ∧ I k u):
    ∃ n≤((List.range k).map bound).sum+2,∃ u,
      Ticks (TM2.step (machine lay dest hd producer start)) n (active .next r s) ⟨none,none,u⟩ ∧ I 0 u := by
  induction k generalizing s r with
  | zero=>exact ⟨2,by simp,s,finish lay dest hd producer start s r (by simpa using hrem 0 s hi),hi⟩
  | succ k ih=>
    obtain ⟨n,hn,u,hu,hI⟩:=hstep k s r hi
    obtain ⟨m,hm,v,hv,hvI⟩:=ih u none hI
    refine ⟨n+m,?_,v,ticks_join hu hv,hvI⟩
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    omega

end
end SharpSparseBases.Algorithm.Binary.PrefixController
