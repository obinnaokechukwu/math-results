module
public import SharpSparseBases.AlgorithmMachineAddressQueueTail

/-! Serial raw entry jobs and explicit literal marker commands. Each
entry runs the actual address queue through the same stack owners and
retains its physically unconsumed suffix. Row/factor delimiters are
pushed individually, never by an unbounded string operation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressAction
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

abbrev Bank := AddressQueueLoop.Bank
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
inductive Phase
  | next | flag | marker | entry (p : AddressQueueLoop.Phase) | done | error
deriving DecidableEq, Repr, Fintype
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def layout : Layout AddressQueueLoop.Alphabet Alphabet :=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩

def go (p : Phase) : Stmt := .goto fun _=>p
def get (p : Stmt) : Stmt := .pop none (fun _ x=>x) p
def machine : Phase→Stmt
  | .next=>get (.goto fun
      | some true=>.entry (.load .next) | some false=>.flag | none=>.error)
  | .flag=>get (.goto fun
      | some true=>.marker | some false=>.done | none=>.error)
  | .marker=>get (.branch Option.isSome
      (.push (some .stream) (fun x=>x.getD false) (go .next)) (go .error))
  | .entry p=>relocate layout Phase.entry (fun _=>.next) (AddressQueueLoop.machine p)
  | .done=>.halt
  | .error=>.halt

def active (p : Phase) (r : Reg) (queue table out : List Bool) : Cfg :=
  ⟨some p,r,AddressQueueLoad.owners queue [] [] [] table out⟩

def input (queue table out : List Bool) (r : Reg) : Cfg := active .next r queue table out
def output (queue table out : List Bool) : Cfg := ⟨none,some false,AddressQueueLoad.owners queue [] [] [] table out⟩

inductive Action | marker (b : Bool) | entry (q : Degree) (f : Factor)
def actionWire (b w : ℕ) : Action→List Bool
  | .marker x=>[false,true,x]
  | .entry q f=>true::AddressQueueLoop.rawQueue b w q f.reverse

def actionsWire (b w : ℕ) (as : List Action) : List Bool :=
  as.flatMap (actionWire b w)++[false,false]

def chunk (w : ℕ) (prev : CoeffTable) : Action→List Bool
  | .marker b=>[b]
  | .entry q f=>f.flatMap (AddressQueueLoop.termOutput w prev q)

def emit (w : ℕ) (prev : CoeffTable) : List Action→List Bool→List Bool
  | [],out=>out
  | a::as,out=>emit w prev as (chunk w prev a++out)

def valid (b : ℕ) (prev : CoeffTable) : Action→Prop
  | .marker _=>True
  | .entry q f=>(∀ x∈q,x<2^b) ∧
    (∀ m∈f,m.1.length=q.length ∧ ∀ x∈m.1,x<2^b) ∧
    (∀ p∈prev,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b)

def stepPrice (b w : ℕ) (prev : CoeffTable) (a : Action) (tail out : List Bool) : ℕ :=
  match a with
  | .marker _=>3
  | .entry q f=>f.length*AddressQueueLoop.queueTick b w q prev
      (AddressQueueLoop.queueBudget b w q prev f.reverse out+tail.length)+4

def price (b w : ℕ) (prev : CoeffTable) : List Action→List Bool→ℕ
  | [],_=>3
  | a::as,out=>stepPrice b w prev a (actionsWire b w as) out+
    price b w prev as (chunk w prev a++out)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | entry p=>rw [machine,relocate_calls];exact AddressQueueLoop.stack_calls p
  | next | flag | marker | done | error=>decide

private theorem project_id (s : Bank→List Bool) : project layout s=s := by
  funext k;change (s k).map id=s k;simp

set_option linter.unusedSimpArgs false in
private theorem nextStep (b : Bool) (tail table out : List Bool) (r : Reg) :
    TM2.step machine (input (b::tail) table out r)=
      some (active (if b then .entry (.load .next) else .flag) (some b) tail table out) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,input,active,get,go,AddressQueueLoad.owners,Function.update]
  all_goals funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))

set_option linter.unusedSimpArgs false in
private theorem flagStep (b : Bool) (tail table out : List Bool) (r : Reg) :
    TM2.step machine (active .flag r (b::tail) table out)=
      some (active (if b then .marker else .done) (some b) tail table out) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,active,get,go,AddressQueueLoad.owners,Function.update]
  all_goals funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))

set_option linter.unusedSimpArgs false in
private theorem markerStep (b : Bool) (tail table out : List Bool) (r : Reg) :
    TM2.step machine (active .marker r (b::tail) table out)=
      some (input tail table (b::out) (some b)) := by
  simp [TM2.step,TM2.stepAux,machine,input,active,get,go,AddressQueueLoad.owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))

theorem action_run (b w : ℕ) (prev : CoeffTable) (a : Action) (tail out : List Bool) (r : Reg)
    (h : valid b prev a) :
    ∃ n≤stepPrice b w prev a tail out,∃ r',
      Ticks (TM2.step machine) n (input (actionWire b w a++tail)
        (AddressScan.records (AddressScan.degreeWords b prev)) out r)
        (input tail (AddressScan.records (AddressScan.degreeWords b prev)) (chunk w prev a++out) r') := by
  let table:=AddressScan.records (AddressScan.degreeWords b prev)
  cases a with
  | marker x=>
    have h₁:=ticks_one (nextStep false (true::x::tail) table out r)
    have h₂:=ticks_one (flagStep true (x::tail) table out (some false))
    have h₃:=ticks_one (markerStep x tail table out (some true))
    exact ⟨3,le_rfl,some x,ticks_join (ticks_join h₁ h₂) h₃⟩
  | entry q f=>
    obtain ⟨hq,hf,hp⟩:=h
    have h₁:=ticks_one (nextStep true (AddressQueueLoop.rawQueue b w q f.reverse++tail) table out r)
    obtain ⟨n,hn,ht⟩:=AddressQueueLoop.actual_entry_prefix b w q prev f tail out (some true) hq hf hp
    have hr : Related layout Phase.entry (fun _=>.next)
        (AddressQueueLoop.input (AddressQueueLoop.rawQueue b w q f.reverse++tail) table out (some true))
        (active (.entry (.load .next)) (some true) (AddressQueueLoop.rawQueue b w q f.reverse++tail) table out) :=
      ⟨rfl,rfl,project_id _⟩
    obtain ⟨s,hs,hsv,_⟩:=halt_to_next layout Phase.entry (fun _=>.next)
      AddressQueueLoop.machine machine (fun _=>rfl) ht hr
    rw [project_id] at hsv
    subst s
    refine ⟨1+n,?_ ,some false,?_⟩
    · simp only [stepPrice];omega
    · exact ticks_join h₁ hs

theorem full_actions (b w : ℕ) (prev : CoeffTable) (as : List Action) (out : List Bool) (r : Reg)
    (h : ∀ a∈as,valid b prev a) :
    ∃ n≤price b w prev as out,Ticks (TM2.step machine) n
      (input (actionsWire b w as) (AddressScan.records (AddressScan.degreeWords b prev)) out r)
      (output [] (AddressScan.records (AddressScan.degreeWords b prev)) (emit w prev as out)) := by
  let table:=AddressScan.records (AddressScan.degreeWords b prev)
  induction as generalizing out r with
  | nil=>
    have h₁:=ticks_one (nextStep false [false] table out r)
    have h₂:=ticks_one (flagStep false [] table out (some false))
    have h₃ : TM2.step machine (active .done (some false) [] table out)=some (output [] table out):=rfl
    exact ⟨3,le_rfl,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩
  | cons a as ih=>
    obtain ⟨n,hn,r',ht⟩:=action_run b w prev a (actionsWire b w as) out r (h a (by simp))
    obtain ⟨m,hm,hT⟩:=ih (chunk w prev a++out) r' (fun x hx=>h x (by simp [hx]))
    exact ⟨n+m,Nat.add_le_add hn hm,by simpa [actionsWire,emit,List.append_assoc] using ticks_join ht hT⟩

theorem emit_append (w : ℕ) (prev : CoeffTable) (as bs : List Action) (out : List Bool) :
    emit w prev (as++bs) out=emit w prev bs (emit w prev as out) := by
  induction as generalizing out with
  | nil=>rfl
  | cons a as ih=>exact ih _

end SharpSparseBases.Algorithm.Binary.AddressAction
