module
public import SharpSparseBases.AlgorithmMachineRecount
import Mathlib.Tactic

/-! Literal source cell comparison. Each unary coordinate is read from the
candidate and the next retained cell. The finite disagreement counter
saturates at two; no coordinate, row, or conflict relation is a state. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ThinPair
open Turing
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler

inductive Difference | zero | one | many
deriving DecidableEq, Repr, Fintype

def bump : Difference → Difference
  | .zero => .one | .one | .many => .many

def addMismatch (d:Difference) (b:Bool) : Difference := if b then bump d else d

def mismatch : Difference → List ℕ → List ℕ → Difference
  | d, x::xs, y::ys => mismatch (addMismatch d (decide (x≠y))) xs ys
  | d, [], [] => d
  | _, _, _ => .many

inductive Bank | left | right | saved | past
deriving DecidableEq, Repr, Fintype
inductive Phase
  | prefix (d:Difference) | rightPrefix (d:Difference) (b:Bool)
  | digit (d:Difference) | rightDigit (d:Difference) (b:Bool)
  | drainLeft (d:Difference) | drainRight (d:Difference)
  | restore (d:Difference) | done (d:Difference) | error
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def go (p:Phase):Stmt:=.goto fun _=>p

def machine : Phase → Stmt
  | .prefix d => .pop .left (fun _ b=>b) (.branch Option.isSome
      (.push .saved (fun r=>r.getD false) (.goto fun r=>.rightPrefix d (r.getD false))) (go .error))
  | .rightPrefix d b => .pop .right (fun _ r=>r) (.branch (·=some b)
      (.push .past (fun _=>b) (go (if b then .digit d else .restore d))) (go .error))
  | .digit d => .pop .left (fun _ b=>b) (.branch Option.isSome
      (.push .saved (fun r=>r.getD false) (.goto fun r=>.rightDigit d (r.getD false))) (go .error))
  | .rightDigit d b => .pop .right (fun _ r=>r) (.branch Option.isSome
      (.push .past (fun r=>r.getD false) (.goto fun r=>
        if b then if r.getD false then .prefix d else .drainRight (bump d)
        else if r.getD false then .drainLeft (bump d) else .digit d)) (go .error))
  | .drainLeft d => .pop .left (fun _ b=>b) (.branch Option.isSome
      (.push .saved (fun r=>r.getD false) (.goto fun r=>if r.getD false then .prefix d else .drainLeft d)) (go .error))
  | .drainRight d => .pop .right (fun _ b=>b) (.branch Option.isSome
      (.push .past (fun r=>r.getD false) (.goto fun r=>if r.getD false then .prefix d else .drainRight d)) (go .error))
  | .restore d=>.pop .saved (fun _ b=>b) (.branch Option.isSome
      (.push .left (fun r=>r.getD false) (go (.restore d))) (go (.done d)))
  | .done d=>.load (fun _=>some (decide (d=.one))) .halt
  | .error=>.halt

def owners (left right saved past:List Bool):∀k:Bank,List (Alphabet k)
  | .left=>left | .right=>right | .saved=>saved | .past=>past

def cfg (p:Option Phase) (r:Register) (left right saved past:List Bool):Cfg :=
  ⟨p,r,owners left right saved past⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤2 := by
  cases p with
  | rightPrefix d b | rightDigit d b=>cases d <;> cases b <;> decide
  | «prefix» d | digit d | drainLeft d | drainRight d | restore d | done d=>cases d <;> decide
  | error=>decide

set_option linter.unusedSimpArgs false in
private theorem prefixStep (d:Difference) (b:Bool) (l r s p:List Bool) (reg:Register) :
    TM2.step machine (cfg (some (.prefix d)) reg (b::l) r s p)=
      some (cfg (some (.rightPrefix d b)) (some b) l r (b::s) p) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem rightPrefixStep (d:Difference) (b:Bool) (l r s p:List Bool) (reg:Register) :
    TM2.step machine (cfg (some (.rightPrefix d b)) reg l (b::r) s p)=
      some (cfg (some (if b then .digit d else .restore d)) (some b) l r s (b::p)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem digitStep (d:Difference) (b:Bool) (l r s p:List Bool) (reg:Register) :
    TM2.step machine (cfg (some (.digit d)) reg (b::l) r s p)=
      some (cfg (some (.rightDigit d b)) (some b) l r (b::s) p) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem rightDigitStep (d:Difference) (a b:Bool) (l r s p:List Bool) (reg:Register) :
    TM2.step machine (cfg (some (.rightDigit d a)) reg l (b::r) s p)=
      some (cfg (some (if a then if b then .prefix d else .drainRight (bump d)
        else if b then .drainLeft (bump d) else .digit d)) (some b) l r s (b::p)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  refine ⟨rfl,?_⟩
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem drainLeftStep (d:Difference) (b:Bool) (l r s p:List Bool) (reg:Register) :
    TM2.step machine (cfg (some (.drainLeft d)) reg (b::l) r s p)=
      some (cfg (some (if b then .prefix d else .drainLeft d)) (some b) l r (b::s) p) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  refine ⟨rfl,?_⟩
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem drainRightStep (d:Difference) (b:Bool) (l r s p:List Bool) (reg:Register) :
    TM2.step machine (cfg (some (.drainRight d)) reg l (b::r) s p)=
      some (cfg (some (if b then .prefix d else .drainRight d)) (some b) l r s (b::p)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  refine ⟨rfl,?_⟩
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem restoreStep (d:Difference) (b:Bool) (l r s p:List Bool) (reg:Register) :
    TM2.step machine (cfg (some (.restore d)) reg l r (b::s) p)=
      some (cfg (some (.restore d)) (some b) (b::l) r s p) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreEnd (d:Difference) (l r p:List Bool) (reg:Register) :
    TM2.step machine (cfg (some (.restore d)) reg l r [] p)=
      some (cfg (some (.done d)) none l r [] p) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

def digits (n:ℕ):List Bool:=List.replicate n false++[true]

theorem drainLeftRun (d:Difference) (n:ℕ) (l r s p:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (n+1)
      (cfg (some (.drainLeft d)) reg (digits n++l) r s p)
      (cfg (some (.prefix d)) (some true) l r ((digits n).reverse++s) p) := by
  induction n generalizing s reg with
  | zero=>simpa [digits] using ticks_one (drainLeftStep d true l r s p reg)
  | succ n ih=>
    simpa only [digits,List.replicate_succ,List.cons_append,List.append_assoc,List.reverse_cons,List.nil_append,Nat.succ_add] using
      Ticks.cons (drainLeftStep d false (digits n++l) r s p reg) (ih (false::s) (some false))

theorem drainRightRun (d:Difference) (n:ℕ) (l r s p:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (n+1)
      (cfg (some (.drainRight d)) reg l (digits n++r) s p)
      (cfg (some (.prefix d)) (some true) l r s ((digits n).reverse++p)) := by
  induction n generalizing p reg with
  | zero=>simpa [digits] using ticks_one (drainRightStep d true l r s p reg)
  | succ n ih=>
    simpa only [digits,List.replicate_succ,List.cons_append,List.append_assoc,List.reverse_cons,List.nil_append,Nat.succ_add] using
      Ticks.cons (drainRightStep d false l (digits n++r) s p reg) (ih (false::p) (some false))

theorem digitRun (d:Difference) (a b:ℕ) (l r s p:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (a+b+2)
      (cfg (some (.digit d)) reg (digits a++l) (digits b++r) s p)
      (cfg (some (.prefix (addMismatch d (decide (a≠b))))) (some true)
        l r ((digits a).reverse++s) ((digits b).reverse++p)) := by
  induction a generalizing b s p reg with
  | zero=>
    cases b with
    | zero=>
      exact Ticks.cons (digitStep d true l ([true]++r) s p reg)
        (ticks_one (rightDigitStep d true true l r (true::s) p (some true)))
    | succ b=>
      have h:=drainRightRun (bump d) b l r (true::s) (false::p) (some false)
      simpa [digits,addMismatch,List.replicate_succ,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
        Ticks.cons (digitStep d true l (false::(digits b++r)) s p reg)
          (Ticks.cons (rightDigitStep d true false l (digits b++r) (true::s) p (some true)) h)
  | succ a ih=>
    cases b with
    | zero=>
      have h:=drainLeftRun (bump d) a l r (false::s) (true::p) (some true)
      simpa [digits,addMismatch,List.replicate_succ,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
        Ticks.cons (digitStep d false (digits a++l) ([true]++r) s p reg)
          (Ticks.cons (rightDigitStep d false true (digits a++l) r (false::s) p (some false)) h)
    | succ b=>
      have h:=ih b (false::s) (false::p) (some false)
      convert Ticks.cons (digitStep d false (digits a++l) (false::(digits b++r)) s p reg)
        (Ticks.cons (rightDigitStep d false false (digits a++l) (digits b++r) (false::s) p (some false)) h) using 1 <;>
        simp [digits,List.replicate_succ,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem restoreRun (d:Difference) (s l r p:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (s.length+1)
      (cfg (some (.restore d)) reg l r s p)
      (cfg (some (.done d)) none (s.reverse++l) r [] p) := by
  induction s generalizing l reg with
  | nil=>exact ticks_one (restoreEnd d l r p reg)
  | cons b s ih=>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (restoreStep d b l r s p reg) (ih (b::l) (some b))

theorem addrRun (d:Difference) (a b:ℕ) (l r s p:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (a+b+4)
      (cfg (some (.prefix d)) reg (Recount.addrWire a++l) (Recount.addrWire b++r) s p)
      (cfg (some (.prefix (addMismatch d (decide (a≠b))))) (some true)
        l r ((Recount.addrWire a).reverse++s) ((Recount.addrWire b).reverse++p)) := by
  have h:=digitRun d a b l r (true::s) (true::p) (some true)
  convert Ticks.cons (prefixStep d true (digits a++l) (true::(digits b++r)) s p reg)
    (Ticks.cons (rightPrefixStep d true (digits a++l) (digits b++r) (true::s) p (some true)) h) using 1 <;>
    simp [Recount.addrWire,digits,List.reverse_cons,List.append_assoc]

def compareClock : List ℕ → List ℕ → ℕ
  | a::as,b::bs=>a+b+4+compareClock as bs
  | _,_=>2

theorem cellsRun (d:Difference) (a b:List ℕ) (hlen:a.length=b.length)
    (l r s p:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (compareClock a b)
      (cfg (some (.prefix d)) reg (Recount.cellWire a++l) (Recount.cellWire b++r) s p)
      (cfg (some (.restore (mismatch d a b))) (some false)
        l r ((Recount.cellWire a).reverse++s) ((Recount.cellWire b).reverse++p)) := by
  induction a generalizing b d s p reg with
  | nil=>
    have hb:b=[]:=List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst b
    simpa [Recount.cellWire,compareClock,mismatch,digits] using
      Ticks.cons (prefixStep d false l (false::r) s p reg)
        (ticks_one (rightPrefixStep d false l r (false::s) p (some false)))
  | cons x xs ih=>
    cases b with
    | nil=>simp at hlen
    | cons y ys=>
      have h1:=addrRun d x y (Recount.cellWire xs++l) (Recount.cellWire ys++r) s p reg
      have h2:=ih (addMismatch d (decide (x≠y))) ys (by simpa using hlen)
        ((Recount.addrWire x).reverse++s) ((Recount.addrWire y).reverse++p) (some true)
      simpa [Recount.cellWire,compareClock,mismatch,List.reverse_append,List.append_assoc] using ticks_join h1 h2

theorem encoded_pair (a b:List ℕ) (hlen:a.length=b.length) (r p:List Bool) :
    Ticks (TM2.step machine) (compareClock a b+(Recount.cellWire a).length+1)
      (cfg (some (.prefix .zero)) none (Recount.cellWire a) (Recount.cellWire b++r) [] p)
      (cfg (some (.done (mismatch .zero a b))) none (Recount.cellWire a) r [] ((Recount.cellWire b).reverse++p)) := by
  have h1:=cellsRun .zero a b hlen [] r [] p none
  have h2:=restoreRun (mismatch .zero a b) (Recount.cellWire a).reverse [] r ((Recount.cellWire b).reverse++p) (some false)
  simp only [List.append_nil] at h1
  simpa only [List.reverse_reverse,List.append_nil,List.length_reverse,Nat.add_assoc] using ticks_join h1 h2

theorem encoded_pair_halt (a b:List ℕ) (hlen:a.length=b.length) (r p:List Bool) :
    Ticks (TM2.step machine) (compareClock a b+(Recount.cellWire a).length+2)
      (cfg (some (.prefix .zero)) none (Recount.cellWire a) (Recount.cellWire b++r) [] p)
      (cfg none (some (decide (mismatch .zero a b=.one))) (Recount.cellWire a) r [] ((Recount.cellWire b).reverse++p)) := by
  have h1:=encoded_pair a b hlen r p
  have h2:TM2.step machine (cfg (some (.done (mismatch .zero a b))) none (Recount.cellWire a) r [] ((Recount.cellWire b).reverse++p))=
      some (cfg none (some (decide (mismatch .zero a b=.one))) (Recount.cellWire a) r [] ((Recount.cellWire b).reverse++p)):=rfl
  simpa only [Nat.add_assoc] using ticks_join h1 (ticks_one h2)

end SharpSparseBases.Algorithm.Binary.ThinPair
