module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Physical floor-logarithm: reverse a literal low-endian word while
saving its bits, skip high zeroes, count bits strictly below the leading
one, then restore the original word. The output is an actual unary count. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BinaryLog
open Turing
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler

def remaining : List Bool→ℕ
  | []=>0
  | false::xs=>remaining xs
  | true::xs=>xs.length

theorem value_append_bit (xs:List Bool) (b:Bool) :
    value (xs++[b])=value xs+2^xs.length*b.toNat := by
  induction xs with
  | nil=>simp [value]
  | cons a xs ih=>
    simp only [List.cons_append,value,List.length_cons,pow_succ',ih]
    ring

theorem remaining_reverse (xs:List Bool):remaining xs.reverse=Nat.log 2 (value xs):=by
  induction xs using List.reverseRecOn with
  | nil=>rfl
  | append_singleton xs b ih=>
    rw [List.reverse_append,value_append_bit]
    cases b with
    | false=>simpa [remaining] using ih
    | true=>
      simp only [Bool.toNat_true,mul_one,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,remaining,List.length_reverse]
      symm
      have hv:=value_lt xs
      exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ];omega)

inductive Bank | input | saved | rev | count
deriving DecidableEq,Repr,Fintype
inductive Phase | reverse | seek | count | restore | done
deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p

def machine : Phase→Stmt
  | .reverse=>.pop .input (fun _ b=>b) (.branch Option.isSome
      (.push .saved (fun b=>b.getD false) (.push .rev (fun b=>b.getD false) (go .reverse))) (go .seek))
  | .seek=>.pop .rev (fun _ b=>b) (.goto fun
      | some false=>.seek | some true=>.count | none=>.restore)
  | .count=>.pop .rev (fun _ b=>b) (.branch Option.isSome
      (.push .count (fun _=>false) (go .count)) (go .restore))
  | .restore=>.pop .saved (fun _ b=>b) (.branch Option.isSome
      (.push .input (fun b=>b.getD false) (go .restore)) (go .done))
  | .done=>.halt

def owners (x s r c:List Bool):Bank→List Bool
  | .input=>x | .saved=>s | .rev=>r | .count=>c
def cfg (p:Option Phase) (reg:Register) (x s r c:List Bool):Cfg :=
  ⟨p,reg,owners x s r c⟩

theorem stack_calls (q:Phase):stackCalls (machine q)≤3 := by cases q <;> decide

set_option linter.unusedSimpArgs false in
private theorem reverseStep (b:Bool) (x s r c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .reverse) reg (b::x) s r c)=
      some (cfg (some .reverse) (some b) x (b::s) (b::r) c) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem reverseEnd (s r c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .reverse) reg [] s r c)=
      some (cfg (some .seek) none [] s r c) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem reverseRun (x s r c:List Bool) (reg:Register):
    Ticks (TM2.step machine) (x.length+1)
      (cfg (some .reverse) reg x s r c)
      (cfg (some .seek) none [] (x.reverse++s) (x.reverse++r) c) := by
  induction x generalizing s r reg with
  | nil=>exact ticks_one (reverseEnd s r c reg)
  | cons b x ih=>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (reverseStep b x s r c reg) (ih (b::s) (b::r) (some b))

set_option linter.unusedSimpArgs false in
private theorem countStep (b:Bool) (s r c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .count) reg [] s (b::r) c)=
      some (cfg (some .count) (some b) [] s r (false::c)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem countEnd (s c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .count) reg [] s [] c)=
      some (cfg (some .restore) none [] s [] c) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem countRun (s r c:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (r.length+1)
      (cfg (some .count) reg [] s r c)
      (cfg (some .restore) none [] s [] (List.replicate r.length false++c)) := by
  induction r generalizing c reg with
  | nil=>exact ticks_one (countEnd s c reg)
  | cons b xs ih=>
    simpa [List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (countStep b s xs c reg) (ih (false::c) (some b))

set_option linter.unusedSimpArgs false in
private theorem seekStep (b:Bool) (s r c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .seek) reg [] s (b::r) c)=
      some (cfg (some (if b then .count else .seek)) (some b) [] s r c) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem seekEnd (s c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .seek) reg [] s [] c)=
      some (cfg (some .restore) none [] s [] c) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem seekRun (s r c:List Bool) (reg:Register):
    Ticks (TM2.step machine) (r.length+1)
      (cfg (some .seek) reg [] s r c)
      (cfg (some .restore) none [] s [] (List.replicate (remaining r) false++c)) := by
  induction r generalizing reg with
  | nil=>exact ticks_one (seekEnd s c reg)
  | cons b r ih=>
    cases b with
    | false=>simpa [remaining,Nat.add_assoc,Nat.add_comm] using Ticks.cons (seekStep false s r c reg) (ih (some false))
    | true=>simpa [remaining,Nat.add_assoc,Nat.add_comm] using Ticks.cons (seekStep true s r c reg) (countRun s r c (some true))

set_option linter.unusedSimpArgs false in
private theorem restoreStep (b:Bool) (x s c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .restore) reg x (b::s) [] c)=
      some (cfg (some .restore) (some b) (b::x) s [] c) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem restoreEnd (x c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .restore) reg x [] [] c)=
      some (cfg (some .done) none x [] [] c) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem restoreRun (x s c:List Bool) (reg:Register):
    Ticks (TM2.step machine) (s.length+2)
      (cfg (some .restore) reg x s [] c)
      (cfg none none (s.reverse++x) [] [] c) := by
  induction s generalizing x reg with
  | nil=>exact Ticks.cons (restoreEnd x c reg) (ticks_one rfl)
  | cons b s ih=>
    simpa [List.reverse_cons,List.append_assoc,show 1+(s.length+2)=s.length+3 by omega,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (restoreStep b x s c reg) (ih (b::x) (some b))

theorem encoded_log (w n:ℕ) (hn:n<2^w):
    Ticks (TM2.step machine) (3*w+4)
      (cfg (some .reverse) none (bits w n) [] [] [])
      (cfg none none (bits w n) [] [] (List.replicate (Nat.log 2 n) false)) := by
  have h1:=reverseRun (bits w n) [] [] [] none
  have h2:=seekRun (bits w n).reverse (bits w n).reverse [] none
  have h3:=restoreRun [] (bits w n).reverse (List.replicate (remaining (bits w n).reverse) false) none
  simp only [bits_length,List.append_nil,List.length_reverse,List.reverse_reverse] at h1 h2 h3
  have he:remaining (bits w n).reverse=Nat.log 2 n:=by rw [remaining_reverse,value_bits hn]
  rw [he] at h2 h3
  convert ticks_join (ticks_join h1 h2) h3 using 1 ; omega

end SharpSparseBases.Algorithm.Binary.BinaryLog
