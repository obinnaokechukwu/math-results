module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic
/-! Paid unary twice-product for the literal threshold count 2*mult*k.
Each outer unit scans the inner tokens, pushes two output units per
inner token, and restores the original inner row. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryTwiceProduct
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | outer | inner | saved | out deriving DecidableEq, Repr, Fintype
inductive Phase | next | read | restore | done deriving DecidableEq, Repr, Fintype
instance:Inhabited Phase:=⟨.next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next=>.pop .outer (fun _ b=>b) (.branch Option.isSome (go .read) (go .done))
  | .read=>.pop .inner (fun _ b=>b) (.branch Option.isSome
    (.push .saved (fun _=>true) (.push .out (fun _=>true) (.push .out (fun _=>true) (go .read)))) (go .restore))
  | .restore=>.pop .saved (fun _ b=>b) (.branch Option.isSome (.push .inner (fun _=>true) (go .restore)) (go .next))
  | .done=>.halt
def tok (n:ℕ):List Bool:=List.replicate n true
def owners (a b c q:ℕ):Bank→List Bool
  | .outer=>tok a | .inner=>tok b | .saved=>tok c | .out=>tok q
def cfg (p:Option Phase) (r:Register) (a b c q:ℕ):Cfg:=⟨p,r,owners a b c q⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by cases p <;> decide
set_option linter.unusedSimpArgs false in
theorem nextStep (v:Register) (a:ℕ) (b:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .next) v (a+1) b c q)=some (cfg (some .read) (some true) a b c q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem nextEnd (v:Register) (b:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .next) v 0 b c q)=some (cfg (some .done) none 0 b c q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
set_option linter.unusedSimpArgs false in
theorem readStep (v:Register) (a:ℕ) (b:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .read) v a (b+1) c q)=some (cfg (some .read) (some true) a b (c+1) (q+2)):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem readEnd (v:Register) (a:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .read) v a 0 c q)=some (cfg (some .restore) none a 0 c q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
set_option linter.unusedSimpArgs false in
theorem restoreStep (v:Register) (a:ℕ) (b:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .restore) v a b (c+1) q)=some (cfg (some .restore) (some true) a (b+1) c q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem restoreEnd (v:Register) (a:ℕ) (b:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .restore) v a b 0 q)=some (cfg (some .next) none a b 0 q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]

theorem readRun (a b c q:ℕ) (v:Register):
    Ticks (TM2.step machine) (b+1) (cfg (some .read) v a b c q)
      (cfg (some .restore) none a 0 (c+b) (q+2*b)):=by
  induction b generalizing c q v with
  | zero=>simpa using ticks_one (readEnd v a c q)
  | succ b ih=>simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (readStep v a b c q)) (ih (c+1) (q+2) (some true)))

theorem restoreRun (a b c q:ℕ) (v:Register):
    Ticks (TM2.step machine) (c+1) (cfg (some .restore) v a b c q)
      (cfg (some .next) none a (b+c) 0 q):=by
  induction c generalizing b v with
  | zero=>simpa using ticks_one (restoreEnd v a b q)
  | succ c ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (restoreStep v a b c q)) (ih (b+1) (some true)))

theorem oneOuter (a b q:ℕ) (v:Register):
    Ticks (TM2.step machine) (2*b+3) (cfg (some .next) v (a+1) b 0 q)
      (cfg (some .next) none a b 0 (q+2*b)):=by
  have h1:=ticks_one (nextStep v a b 0 q)
  have h2:=readRun a b 0 q (some true)
  simp only [Nat.zero_add] at h2
  have h3:=restoreRun a 0 b (q+2*b) none
  simp only [Nat.zero_add] at h3
  convert ticks_join (ticks_join h1 h2) h3 using 1;omega

theorem allOuter (a b q:ℕ) (v:Register):
    Ticks (TM2.step machine) (a*(2*b+3)+1) (cfg (some .next) v a b 0 q)
      (cfg (some .done) none 0 b 0 (q+2*a*b)):=by
  induction a generalizing q v with
  | zero=>simpa using ticks_one (nextEnd v b 0 q)
  | succ a ih=>
    have h1:=oneOuter a b q v
    have h2:=ih (q+2*b) none
    rw [Nat.add_mul,one_mul]
    have he:q+2*b+2*a*b=q+2*(a+1)*b:=by ring
    rw [he] at h2
    convert ticks_join h1 h2 using 1;omega

theorem encoded_product (a b:ℕ):
    Ticks (TM2.step machine) (a*(2*b+3)+2) (cfg (some .next) none a b 0 0)
      (cfg none none 0 b 0 (2*a*b)):=by
  have h1:=allOuter a b 0 none
  simp only [Nat.zero_add] at h1
  have h2:TM2.step machine (cfg (some .done) none 0 b 0 (2*a*b))=some (cfg none none 0 b 0 (2*a*b)):=rfl
  simpa [Nat.add_assoc] using ticks_join h1 (ticks_one h2)

end SharpSparseBases.Algorithm.Binary.UnaryTwiceProduct
