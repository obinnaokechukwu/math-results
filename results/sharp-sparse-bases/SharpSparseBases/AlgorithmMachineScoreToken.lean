module
public import SharpSparseBases.AlgorithmMachineFieldPacket

/-! Actual candidate label token loader from the same physical candidate
stream. The token may be a column/rank word of arbitrary length. It is
loaded by marked bits, preserving all subsequent raw score packets. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreToken
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
inductive Bank | stream | token deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | marker | bit | done | error deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def owners (stream token : List Bool) : ∀ k:Bank,List (Alphabet k)
  | .stream=>stream | .token=>token
def cfg (p:Option Phase) (r:Register) (stream token:List Bool):Cfg:=⟨p,r,owners stream token⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .marker=>.pop .stream (fun _ x=>x) (.goto fun
    | some true=>.bit | some false=>.done | none=>.error)
  | .bit=>.pop .stream (fun _ x=>x) (.branch Option.isSome
      (.push .token (fun x=>x.getD false) (go .marker)) (go .error))
  | .done | .error=>.halt
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> decide
set_option linter.unusedSimpArgs false in
theorem load_prefix (word tail token:List Bool) (r:Register) :
    Ticks (TM2.step machine) (2*word.length+2)
      (cfg (some .marker) r (CoeffLoad.bitField word++tail) token)
      (cfg none (some false) tail (word.reverse++token)) := by
  induction word generalizing token r with
  | nil=>
    have h:TM2.step machine (cfg (some .marker) r (false::tail) token)=
      some (cfg (some .done) (some false) tail token):=by
      simp [machine,cfg,owners,TM2.step,TM2.stepAux,Function.update]
      funext k;cases k <;> rfl
    exact Ticks.cons h (ticks_one (by rfl))
  | cons a word ih=>
    let s:=CoeffLoad.bitField word++tail
    have h₁:TM2.step machine (cfg (some .marker) r (true::a::s) token)=
      some (cfg (some .bit) (some true) (a::s) token):=by
      simp [machine,cfg,owners,TM2.step,TM2.stepAux,Function.update]
      funext k;cases k <;> rfl
    have h₂:TM2.step machine (cfg (some .bit) (some true) (a::s) token)=
      some (cfg (some .marker) (some a) s (a::token)):=by
      simp [machine,cfg,owners,TM2.step,TM2.stepAux,Function.update,go]
      funext k;cases k <;> rfl
    have h:=ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) (ih (a::token) (some a))
    simpa [s,CoeffLoad.bitField,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem encoded (word tail:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*word.length+2)
      (cfg (some .marker) r (CoeffLoad.bitField word.reverse++tail) [])
      (cfg none (some false) tail word) := by
  simpa using load_prefix word.reverse tail [] r

end SharpSparseBases.Algorithm.Binary.ScoreToken
