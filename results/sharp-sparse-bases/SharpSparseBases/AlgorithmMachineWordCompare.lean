module
public import SharpSparseBases.AlgorithmMachineCompare
import Mathlib.Tactic

/-! Compare two physically owned words without consuming either input.
The actual ripple borrow is followed by paid restoration of both operands. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WordCompare
open Turing
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler
inductive Bank | left | right | saveLeft | saveRight
deriving DecidableEq,Repr,Fintype
inductive Phase | left (b:Bool) | right (b a:Bool) | restoreLeft (ok:Bool) | restoreRight (ok:Bool) | done (ok:Bool) | error
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p

def machine : Phase→Stmt
  | .left b=>.pop .left (fun _ a=>a) (.branch Option.isSome
      (.push .saveLeft (fun a=>a.getD false) (.goto fun a=>.right b (a.getD false))) (go (.restoreLeft (!b))))
  | .right b a=>.pop .right (fun _ c=>c) (.branch Option.isSome
      (.push .saveRight (fun c=>c.getD false) (.goto fun c=>.left (cell a (c.getD false) b).2)) (go .error))
  | .restoreLeft ok=>.pop .saveLeft (fun _ b=>b) (.branch Option.isSome
      (.push .left (fun b=>b.getD false) (go (.restoreLeft ok))) (go (.restoreRight ok)))
  | .restoreRight ok=>.pop .saveRight (fun _ b=>b) (.branch Option.isSome
      (.push .right (fun b=>b.getD false) (go (.restoreRight ok))) (go (.done ok)))
  | .done ok=>.load (fun _=>some ok) .halt
  | .error=>.halt

def owners (l r s t:List Bool):Bank→List Bool
  | .left=>l | .right=>r | .saveLeft=>s | .saveRight=>t
def cfg (p:Option Phase) (reg:Register) (l r s t:List Bool):Cfg :=
  ⟨p,reg,owners l r s t⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | left b | restoreLeft b | restoreRight b | done b=>cases b <;> decide
  | right b a=>cases b <;> cases a <;> decide
  | error=>decide

set_option linter.unusedSimpArgs false in
private theorem leftStep (b a:Bool) (l r s t:List Bool) (reg:Register):
    TM2.step machine (cfg (some (.left b)) reg (a::l) r s t)=
      some (cfg (some (.right b a)) (some a) l r (a::s) t) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem rightStep (b a c:Bool) (l r s t:List Bool) (reg:Register):
    TM2.step machine (cfg (some (.right b a)) reg l (c::r) s t)=
      some (cfg (some (.left (cell a c b).2)) (some c) l r s (c::t)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem leftEnd (b:Bool) (s t:List Bool) (reg:Register):
    TM2.step machine (cfg (some (.left b)) reg [] [] s t)=
      some (cfg (some (.restoreLeft (!b))) none [] [] s t) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem compareRun (b:Bool) (l r s t:List Bool) (h:l.length=r.length) (reg:Register):
    Ticks (TM2.step machine) (2*l.length+1)
      (cfg (some (.left b)) reg l r s t)
      (cfg (some (.restoreLeft (!(subtract l r b).2))) none [] [] (l.reverse++s) (r.reverse++t)) := by
  induction l generalizing r b s t reg with
  | nil=>cases r with
    | nil=>exact ticks_one (leftEnd b s t reg)
    | cons=>simp at h
  | cons a l ih=>cases r with
    | nil=>simp at h
    | cons c r=>
      have h1:=leftStep b a l (c::r) s t reg
      have h2:=rightStep b a c l r (a::s) t (some a)
      have h3:=ih (cell a c b).2 r (a::s) (c::t) (by simpa using h) (some c)
      convert Ticks.cons h1 (Ticks.cons h2 h3) using 1;
        simp [subtract,List.reverse_cons,List.append_assoc]

set_option linter.unusedSimpArgs false in
private theorem restoreLeftStep (ok b:Bool) (l r s t:List Bool) (reg:Register):
    TM2.step machine (cfg (some (.restoreLeft ok)) reg l r (b::s) t)=
      some (cfg (some (.restoreLeft ok)) (some b) (b::l) r s t) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem restoreLeftEnd (ok:Bool) (l r t:List Bool) (reg:Register):
    TM2.step machine (cfg (some (.restoreLeft ok)) reg l r [] t)=
      some (cfg (some (.restoreRight ok)) none l r [] t) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem restoreLeftRun (ok:Bool) (l r s t:List Bool) (reg:Register):
    Ticks (TM2.step machine) (s.length+1)
      (cfg (some (.restoreLeft ok)) reg l r s t)
      (cfg (some (.restoreRight ok)) none (s.reverse++l) r [] t) := by
  induction s generalizing l reg with
  | nil=>exact ticks_one (restoreLeftEnd ok l r t reg)
  | cons b s ih=>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (restoreLeftStep ok b l r s t reg) (ih (b::l) (some b))

set_option linter.unusedSimpArgs false in
private theorem restoreRightStep (ok b:Bool) (l r t:List Bool) (reg:Register):
    TM2.step machine (cfg (some (.restoreRight ok)) reg l r [] (b::t))=
      some (cfg (some (.restoreRight ok)) (some b) l (b::r) [] t) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem restoreRightEnd (ok:Bool) (l r:List Bool) (reg:Register):
    TM2.step machine (cfg (some (.restoreRight ok)) reg l r [] [])=
      some (cfg (some (.done ok)) none l r [] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem restoreRightRun (ok:Bool) (l r t:List Bool) (reg:Register):
    Ticks (TM2.step machine) (t.length+2)
      (cfg (some (.restoreRight ok)) reg l r [] t)
      (cfg none (some ok) l (t.reverse++r) [] []) := by
  induction t generalizing r reg with
  | nil=>exact Ticks.cons (restoreRightEnd ok l r reg) (ticks_one rfl)
  | cons b t ih=>
    simpa [List.reverse_cons,List.append_assoc,show 1+(t.length+2)=t.length+3 by omega,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (restoreRightStep ok b l r t reg) (ih (b::r) (some b))

theorem encoded_compare (w A B:ℕ) (hA:A<2^w) (hB:B<2^w):
    Ticks (TM2.step machine) (4*w+4)
      (cfg (some (.left false)) none (bits w A) (bits w B) [] [])
      (cfg none (some (decide (B≤A))) (bits w A) (bits w B) [] []) := by
  let ok:=!(subtract (bits w A) (bits w B) false).2
  have h1:=compareRun false (bits w A) (bits w B) [] [] (by simp [bits_length]) none
  have h2:=restoreLeftRun ok [] [] (bits w A).reverse (bits w B).reverse none
  have h3:=restoreRightRun ok (bits w A) [] (bits w B).reverse none
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,bits_length] at h1 h2 h3
  have he:ok=decide (B≤A):=by
    unfold ok
    simpa [value_bits hA,value_bits hB] using Compare.borrow_le (bits w B) (bits w A) (by simp [bits_length])
  rw [he] at h3
  rw [←he] at h3
  have hh:=ticks_join (ticks_join h1 h2) h3
  rw [he] at hh
  convert hh using 1 ; omega

end SharpSparseBases.Algorithm.Binary.WordCompare
