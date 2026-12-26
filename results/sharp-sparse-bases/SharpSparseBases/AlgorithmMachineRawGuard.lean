module
public import SharpSparseBases.AlgorithmMachineRawHeader
public import SharpSparseBases.AlgorithmMachineRawSeedWords
public import SharpSparseBases.AlgorithmMachineSparseFallbackSource
public import SharpSparseBases.AlgorithmMachineAuxiliaryPhysicalVerified
import Mathlib.Tactic

/-! Actual binary raw header, width seed and size-only branch. The first
two header words are N and m; further fixed-arity fields reside in their
own physical header banks. The sparse occurrence suffix is not expanded
on the large branch. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawGuard
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank (K:ℕ) | header (k:RawHeader.Bank (K+2)) | seed (k:InitialMaskField.Bank) | guard (k:SparseFallback.Bank)
deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | header (q:RawHeader.Phase (K+2)) | seed (q:RawSeedWords.Phase) | prepare |
  guard (q:SparseFallback.Phase) | stop (large:Bool)
deriving DecidableEq,Repr
noncomputable section
deriving instance Fintype for Phase
end
instance (K:ℕ):Inhabited (Phase K):=⟨.prepare⟩
abbrev Alphabet (K:ℕ) (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (Alphabet K) (Phase K) Register
variable {K:ℕ}

def nKey (K:ℕ):Fin (K+2):=⟨0,by omega⟩
def mKey (K:ℕ):Fin (K+2):=⟨1,by omega⟩
theorem nKey_ne_mKey (K:ℕ):nKey K≠mKey K:=by intro h;have hh:=congrArg Fin.val h;change 0=1 at hh;contradiction

def headerLayout (K:ℕ):Layout (RawHeader.Alphabet (K+2)) (Alphabet K):=
  ⟨⟨Bank.header,fun _ _ h=>Bank.header.inj h⟩,fun _=>Equiv.refl Bool⟩
def seedSlot :InitialMaskField.Bank→Bank K
  | .input=>.header (.field (nKey K)) | k=>.seed k
def seedBack :Bank K→InitialMaskField.Bank
  | .seed k=>k | _=>.input
def seedLayout (K:ℕ):Layout InitialMaskField.Alphabet (Alphabet K):=
  ⟨⟨seedSlot,(show Function.LeftInverse (seedBack (K:=K)) seedSlot from by intro k;cases k <;> rfl).injective⟩,fun _=>Equiv.refl Bool⟩

def guardSlot :SparseFallback.Bank→Bank K
  | .N=>.header (.field (nKey K))
  | .power (.inl .factor)=>.header (.field (mKey K))
  | .power (.inr true)=>.seed .radix
  | .reps .stream=>.header .stream
  | k=>.guard k
def guardBack :Bank K→SparseFallback.Bank
  | .header (.field i)=>if i=nKey K then .N else .power (.inl .factor)
  | .header .stream=>.reps .stream
  | .seed .radix=>.power (.inr true)
  | .guard k=>k
  | _=>.N
theorem guard_inverse :Function.LeftInverse (guardBack (K:=K)) guardSlot:=by
  intro k
  cases k with
  | N=>simp [guardSlot,guardBack]
  | power p=>cases p with
    | inl p=>cases p <;> simp [guardSlot,guardBack,Ne.symm (nKey_ne_mKey K)]
    | inr b=>cases b <;> rfl
  | save b=>rfl
  | reps p=>cases p <;> rfl
def guardLayout (K:ℕ):Layout SparseFallback.Alphabet (Alphabet K):=
  ⟨⟨guardSlot,guard_inverse.injective⟩,fun _=>Equiv.refl Bool⟩

def expKey :Bank K:=.guard (.power FixedPower.count)
def pushCount :ℕ→Stmt K
  | 0=>.goto fun _=>.guard (.power .initial)
  | n+1=>.push expKey (fun _=>false) (pushCount n)
def machine (h:ℕ):Phase K→Stmt K
  | .header q=>relocate (headerLayout K) Phase.header (fun _=>.seed (.field (.read true))) (RawHeader.machine q)
  | .seed q=>relocate (seedLayout K) Phase.seed (fun _=>.prepare) (RawSeedWords.machine q)
  | .prepare=>pushCount (2*h)
  | .guard q=>relocate (guardLayout K) Phase.guard (fun r=>.stop (r.getD false)) (SparseFallback.machine q)
  | .stop _=>.halt

def rawStacks (fields:Fin (K+2)→List Bool) (rs:List SparseRepresentatives.Request):Bank K→List Bool
  | .header k=>(RawHeader.input fields (SparseRepresentatives.inputWire rs)).stk k
  | _=>[]
def input (fields:Fin (K+2)→List Bool) (rs:List SparseRepresentatives.Request):Cfg K:=
  ⟨some (.header (RawHeader.phaseAt (K+2) 0)),none,rawStacks fields rs⟩

theorem pushCount_aux (n:ℕ) (s:Bank K→List Bool) :
    TM2.stepAux (pushCount n) (none:Register) s=
      (⟨some (.guard (.power .initial)),none,Function.update s expKey (List.replicate n false++s expKey)⟩:Cfg K):=by
  induction n generalizing s with
  | zero=>simp [pushCount,Function.update_eq_self]
  | succ n ih=>
    simp only [pushCount,TM2.stepAux.eq_1]
    rw [ih]
    congr 1
    funext k
    by_cases hh:k=expKey
    · subst k;simp [List.replicate_succ',List.append_assoc]
    · simp [Function.update_of_ne hh]

theorem headerRun (h:ℕ) (fields:Fin (K+2)→List Bool) (rs:List SparseRepresentatives.Request):
    ∃ s, Ticks (TM2.step (machine h)) (RawHeader.costFrom fields 0+1) (input fields rs)
      ⟨some (.seed (.field (.read true))),none,s⟩ ∧
      (∀ k,s (.header k)=(RawHeader.output fields (SparseRepresentatives.inputWire rs)).stk k) ∧
      (∀ j,(∀ k,j≠Bank.header k)→s j=[]):=by
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (headerLayout K) Phase.header (fun _=>.seed (.field (.read true)))
    RawHeader.machine (machine h) (fun _=>rfl) (RawHeader.encoded_header fields (SparseRepresentatives.inputWire rs))
    (b:=input fields rs) (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  refine ⟨s,hs,?_,?_⟩
  · intro k;have hh:=congrFun hp k;change List.map id (s (.header k))=_ at hh;rw [List.map_id] at hh;exact hh
  · intro j hj;cases j with
    | header k=>exact False.elim (hj k rfl)
    | _=>exact hf _ hj

theorem seedRun (h w N:ℕ) (hw:0<w) (s:Bank K→List Bool)
    (hn:s (.header (.field (nKey K)))=bits w N)
    (hs:∀k,s (.seed k)=[]):
    ∃ t,Ticks (TM2.step (machine h)) (2*w+5) ⟨some (.seed (.field (.read true))),none,s⟩
      ⟨some .prepare,none,t⟩ ∧
      (∀k,t (seedSlot k)=(RawSeedWords.cfg none (bits w N) (bits w 0) (bits w 1)).stk k) ∧
      (∀ j,(∀ k,j≠seedSlot k)→t j=s j):=by
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (seedLayout K) Phase.seed (fun _=>.prepare) RawSeedWords.machine (machine h)
    (fun _=>rfl) (RawSeedWords.encoded_binary w N hw) (b:=⟨some (.seed (.field (.read true))),none,s⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> first | exact hn | exact hs _)
  refine ⟨t,ht,?_,hf⟩
  intro k;have hh:=congrFun hp k;change List.map id (t (seedSlot k))=_ at hh;rw [List.map_id] at hh;exact hh

theorem guardRun (h w N m:ℕ) (hw:0<w) (hN:N<2^w) (hm:0<m) (hmb:m<2^w) (hfit:m^(2*h)<2^w)
    (rs:List SparseRepresentatives.Request) (s:Bank K→List Bool)
    (hs:∀k,s (guardSlot k)=(SparseFallback.input w h N m rs).stk k):
    ∃ t≤SparseFallback.clock w h rs,∃ z,Ticks (TM2.step (machine h)) t
      ⟨some (.guard (.power .initial)),none,s⟩
      ⟨some (.stop (decide (m^(2*h)<N))),some (decide (m^(2*h)<N)),z⟩ ∧
      (∀ k,z (guardSlot k)=(SparseFallback.final (decide (m^(2*h)<N)) w h N m rs).stk k) ∧
      (∀ j,(∀k,j≠guardSlot k)→z j=s j):=by
  obtain ⟨t,ht,hr⟩:=SparseFallback.encoded_branch w h N m hw hN hm hmb hfit rs
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next (guardLayout K) Phase.guard (fun r=>.stop (r.getD false))
    SparseFallback.machine (machine h) (fun _=>rfl) hr (b:=⟨some (.guard (.power .initial)),none,s⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];exact hs _)
  refine ⟨t,ht,z,hz,?_,hf⟩
  intro k;have hh:=congrFun hp k;change List.map id (z (guardSlot k))=_ at hh;rw [List.map_id] at hh;exact hh


theorem encoded_raw_branch (h w N m:ℕ) (hw:0<w) (hN:N<2^w) (hm:0<m) (hmb:m<2^w) (hfit:m^(2*h)<2^w)
    (fields:Fin (K+2)→List Bool) (hfn:fields (nKey K)=bits w N) (hfm:fields (mKey K)=bits w m)
    (rs:List SparseRepresentatives.Request):
    ∃ n≤RawHeader.costFrom fields 0+1+(2*w+5)+1+SparseFallback.clock w h rs+1,∃ z,
      Ticks (TM2.step (machine h)) n (input fields rs)
        ⟨none,some (decide (m^(2*h)<N)),z⟩ ∧
      (∀ k,z (guardSlot k)=(SparseFallback.final (decide (m^(2*h)<N)) w h N m rs).stk k) ∧
      (∀ i,i≠nKey K→i≠mKey K→z (.header (.field i))=fields i):=by
  obtain ⟨a,ha,haP,haF⟩:=headerRun h fields rs
  have haN:a (.header (.field (nKey K)))=bits w N:=by rw [haP];exact hfn
  obtain ⟨b,hb,hbP,hbF⟩:=seedRun h w N hw a haN (fun k=>haF _ (by intro j hj;cases hj))
  have hbN:b (.header (.field (nKey K)))=bits w N:=hbP .input
  have hbM:b (.header (.field (mKey K)))=bits w m:=by
    rw [hbF _ (fun k hk=>by cases k <;> first | exact (Ne.symm (nKey_ne_mKey K)) (RawHeader.Bank.field.inj (Bank.header.inj hk)) | cases hk),haP]
    exact hfm
  have hbRaw:b (.header .stream)=SparseRepresentatives.inputWire rs:=by
    rw [hbF _ (fun k hk=>by cases k <;> cases hk),haP];rfl
  have hbOne:b (.seed .radix)=bits w 1:=hbP .radix
  have hbOther:∀ k,b (.guard k)=[]:=fun k=>
    (hbF _ (fun i hi=>by cases i <;> cases hi)).trans (haF _ (fun i hi=>by cases hi))
  let c:=Function.update b expKey (List.replicate (2*h) false)
  have hc:TM2.step (machine h) (⟨some .prepare,none,b⟩:Cfg K)=
      some (⟨some (.guard (.power .initial)),none,c⟩:Cfg K):=by
    simp only [TM2.step.eq_2,machine,pushCount_aux]
    rw [show b expKey=[] from hbOther _ ,List.append_nil]
  have hcOther:∀ k:Bank K,k≠expKey→c k=b k:=by intro k hk;exact Function.update_of_ne hk _ _
  have hcExp:c expKey=List.replicate (2*h) false:=Function.update_self _ _ _
  have hGuard:∀k,c (guardSlot k)=(SparseFallback.input w h N m rs).stk k:=by
    intro k
    cases k with
    | N=>
      rw [show guardSlot (K:=K) SparseFallback.Bank.N=.header (.field (nKey K)) from rfl,hcOther _ (by intro e;cases e)]
      exact hbN
    | power p=>cases p with
      | inr p=>cases p with
        | false=>exact hcExp
        | true=>
          rw [show guardSlot (K:=K) (.power (.inr true))=.seed .radix from rfl,hcOther _ (by intro e;cases e)]
          exact hbOne
      | inl p=>cases p <;>
        simp only [guardSlot,SparseFallback.input,SparseFallback.cfg,SparseFallback.owners,FixedPower.input,FixedPower.cfg,FixedPower.owners] <;>
        rw [hcOther _ (by intro e;cases e)] <;> first | exact hbM | exact hbOther _
    | save p=>
      rw [show guardSlot (K:=K) (.save p)=.guard (.save p) from rfl,hcOther _ (by intro e;cases e)]
      exact hbOther _
    | reps p=>cases p <;>
      simp only [guardSlot,SparseFallback.input,SparseFallback.cfg,SparseFallback.owners,SparseRepresentatives.input,SparseRepresentatives.cfg,SparseRepresentatives.owners] <;>
      rw [hcOther _ (by intro e;cases e)] <;> first | exact hbRaw | exact hbOther _
  obtain ⟨t,ht,z,hz,hzP,hzF⟩:=guardRun h w N m hw hN hm hmb hfit rs c hGuard
  have hstop:Ticks (TM2.step (machine h)) 1
      (⟨some (.stop (decide (m^(2*h)<N))),some (decide (m^(2*h)<N)),z⟩:Cfg K)
      ⟨none,some (decide (m^(2*h)<N)),z⟩:=ticks_one rfl
  refine ⟨RawHeader.costFrom fields 0+1+(2*w+5)+1+t+1,by omega,z,
    ticks_join (ticks_join (ticks_join (ticks_join ha hb) (ticks_one hc)) hz) hstop,hzP,?_⟩
  intro i hi hn
  rw [hzF _ (fun k hk=>by
    cases k with
    | N=>exact hi (RawHeader.Bank.field.inj (Bank.header.inj hk))
    | power p=>cases p with
      | inl p=>cases p <;> first | exact hn (RawHeader.Bank.field.inj (Bank.header.inj hk)) | cases hk
      | inr b=>cases b <;> cases hk
    | save b=>cases hk
    | reps p=>cases p <;> cases hk),hcOther _ (by intro e;cases e),
    hbF _ (fun k hk=>by cases k <;> first | exact hi (RawHeader.Bank.field.inj (Bank.header.inj hk)) | cases hk),haP]
  rfl

theorem pushCount_calls (n:ℕ):stackCalls (pushCount (K:=K) n)=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [pushCount,stackCalls,ih]

theorem stack_calls (h:ℕ) (p:Phase K):stackCalls (machine h p)≤2*h+4:=by
  cases p with
  | header q=>rw [machine,relocate_calls];exact (RawHeader.stack_calls q).trans (by omega)
  | seed q=>
    rw [machine,relocate_calls]
    cases q with
    | field q=>rw [RawSeedWords.machine,relocate_calls];exact (InitialMaskField.stack_calls false q).trans (by omega)
    | one=>simp [RawSeedWords.machine,stackCalls]
    | done=>simp [RawSeedWords.machine,stackCalls]
  | prepare=>rw [machine,pushCount_calls];omega
  | guard q=>rw [machine,relocate_calls];exact (SparseFallback.stack_calls q).trans (by omega)
  | stop b=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt K):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (K h:ℕ):∃ S,TM1.Supports (tr (@machine K h)) S:=by
  have H:TM2.Supports (@machine K h) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩

def size (fields:Fin (K+2)→List Bool) (rs:List SparseRepresentatives.Request):ℕ:=
  (RawHeader.wireFrom fields 0).length+(SparseRepresentatives.inputWire rs).length
theorem input_bound (fields:Fin (K+2)→List Bool) (rs:List SparseRepresentatives.Request):Bounded (input fields rs).stk (size fields rs):=by
  intro k
  cases k with
  | header k=>exact RawHeader.input_bound fields (SparseRepresentatives.inputWire rs) k
  | _=>simp [input,rawStacks,size]

def price (S w h:ℕ):ℕ:=4*S+1+(2*w+5)+1+FixedPower.clock w (2*h)+(4*w+4)+2*S+4+1
def ordinaryClock (S w h:ℕ):ℕ:=
  let t:=price S w h
  t*(1+(2*h+4)*(2*(S+(2*h+4)*t)+3))

theorem encoded_raw_branch_one_tape (h w N m:ℕ) (hw:0<w) (hN:N<2^w) (hm:0<m) (hmb:m<2^w) (hfit:m^(2*h)<2^w)
    (fields:Fin (K+2)→List Bool) (hfn:fields (nKey K)=bits w N) (hfm:fields (mKey K)=bits w m)
    (rs:List SparseRepresentatives.Request):
    ∃ z:TapeCfg (Alphabet K) (Phase K) Register,∃ t≤ordinaryClock (size fields rs) w h,∃ stk,
      TrCfg (⟨none,some (decide (m^(2*h)<N)),stk⟩:Cfg K) z ∧
      Ticks (TM1.step (tr (machine h))) t (packedTape (size fields rs) (input fields rs)) z ∧
      (∀ k,stk (guardSlot k)=(SparseFallback.final (decide (m^(2*h)<N)) w h N m rs).stk k) ∧
      (∀ i,i≠nKey K→i≠mKey K→stk (.header (.field i))=fields i):=by
  obtain ⟨a,ha,s,hr,hp,hf⟩:=encoded_raw_branch h w N m hw hN hm hmb hfit fields hfn hfm rs
  have H:=RawHeader.header_cost fields
  have hb:=input_bound fields rs
  have haN:a≤price (size fields rs) w h:=by unfold price size SparseFallback.clock at *;omega
  obtain ⟨z,t,ht,hrel,hT⟩:=translate_run (machine h) hr (packedTape_related _ _ hb) _ (2*h+4) hb (stack_calls h)
  refine ⟨z,t,ht.trans ?_,s,hrel,hT,hp,hf⟩
  dsimp [ordinaryClock]
  rw [Nat.mul_comm a (2*h+4)]
  gcongr

end SharpSparseBases.Algorithm.Binary.RawGuard
