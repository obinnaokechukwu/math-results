module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic
/-! Actual unary power of two by repeated paid doubling. This stage is
called only for a nonempty dyadic class; its source bound 2^v≤r is proved
separately, so the actual unary output never grows exponentially in the
input incidence size. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryPowerTwo
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | exp | word (side:Bool) deriving DecidableEq, Repr, Fintype
inductive Phase | next (side:Bool) | double (side:Bool) | done deriving DecidableEq, Repr, Fintype
instance:Inhabited Phase:=⟨.next false⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next side=>.pop .exp (fun _ b=>b) (.branch Option.isSome (go (.double side)) (go .done))
  | .double side=>.pop (.word side) (fun _ b=>b) (.branch Option.isSome
    (.push (.word (!side)) (fun _=>true) (.push (.word (!side)) (fun _=>true) (go (.double side)))) (go (.next (!side))))
  | .done=>.halt
def tok (n:ℕ):List Bool:=List.replicate n true
def owners (v:ℕ) (side:Bool) (a b:ℕ):Bank→List Bool
  | .exp=>tok v | .word s=>if s=side then tok a else tok b
def cfg (p:Option Phase) (reg:Register) (v:ℕ) (side:Bool) (a b:ℕ):Cfg:=⟨p,reg,owners v side a b⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> decide +revert
set_option linter.unusedSimpArgs false in
theorem nextStep (v a:ℕ) (side:Bool) (r:Register):
    TM2.step machine (cfg (some (.next side)) r (v+1) side a 0)=
      some (cfg (some (.double side)) (some true) v side a 0):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem doubleStep (v a b:ℕ) (side:Bool) (r:Register):
    TM2.step machine (cfg (some (.double side)) r v side (a+1) b)=
      some (cfg (some (.double side)) (some true) v side a (b+2)):=by
  cases side <;> simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
  all_goals funext k;cases k with
    | word s=>cases s <;> rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem doubleEnd (v b:ℕ) (side:Bool) (r:Register):
    TM2.step machine (cfg (some (.double side)) r v side 0 b)=
      some (cfg (some (.next (!side))) none v (!side) b 0):=by
  cases side <;> simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,Function.update]
  all_goals funext k;cases k with
    | word s=>cases s <;> rfl
    | _=>rfl
theorem doubleRun (v a b:ℕ) (side:Bool) (r:Register):
    Ticks (TM2.step machine) (a+1) (cfg (some (.double side)) r v side a b)
      (cfg (some (.next (!side))) none v (!side) (b+2*a) 0):=by
  induction a generalizing b r with
  | zero=>simpa using ticks_one (doubleEnd v b side r)
  | succ a ih=>simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (doubleStep v a b side r)) (ih (b+2) (some true)))
set_option linter.unusedSimpArgs false in
theorem nextEnd (a:ℕ) (side:Bool) (r:Register):
    TM2.step machine (cfg (some (.next side)) r 0 side a 0)=some (cfg (some .done) none 0 side a 0):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,Function.update]
theorem powRun (v a B:ℕ) (hb:a*2^v≤B) (side:Bool) (r:Register):
    ∃n≤v*(B+2)+1,∃outSide,
      Ticks (TM2.step machine) n (cfg (some (.next side)) r v side a 0)
        (cfg (some .done) none 0 outSide (a*2^v) 0):=by
  induction v generalizing a side r with
  | zero=>exact ⟨1,by simp,side,by simpa using ticks_one (nextEnd a side r)⟩
  | succ v ih=>
    have h1:=ticks_one (nextStep v a side r)
    have h2:=doubleRun v a 0 side (some true)
    simp only [Nat.zero_add] at h2
    have hprod:2*a*2^v=a*2^(v+1):=by rw [pow_succ'];ring
    obtain ⟨n,hn,outSide,h3⟩:=ih (2*a) (by rwa [hprod]) (!side) none
    refine ⟨1+(a+1)+n,?_,outSide,?_⟩
    · rw [Nat.add_mul,one_mul]
      have ha:a≤a*2^(v+1):=Nat.le_mul_of_pos_right _ (by positivity)
      omega
    · rw [←hprod]
      exact ticks_join (ticks_join h1 h2) h3
theorem encoded_power (v B:ℕ) (hb:2^v≤B):
    ∃n≤v*(B+2)+2,∃side,Ticks (TM2.step machine) n
      (cfg (some (.next false)) none v false 1 0) (cfg none none 0 side (2^v) 0):=by
  obtain ⟨n,hn,side,h1⟩:=powRun v 1 B (by simpa using hb) false none
  simp only [Nat.one_mul] at h1
  have h2:TM2.step machine (cfg (some .done) none 0 side (2^v) 0)=some (cfg none none 0 side (2^v) 0):=rfl
  exact ⟨n+1,by omega,side,ticks_join h1 (ticks_one h2)⟩
end SharpSparseBases.Algorithm.Binary.UnaryPowerTwo
