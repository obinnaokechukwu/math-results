module
public import SharpSparseBases.AlgorithmMachineStackLinker

/-! Actual two-pass fanout for repeated compact raw fields and unary
width templates. The source is preserved and the second word is
physically created, with the scratch stack cleared. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactCopy
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
inductive Bank | source | work | out deriving DecidableEq, Repr, Fintype
inductive Phase | take | restore | done deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def get (k : Bank) (p : Stmt) : Stmt := .pop k (fun _ x=>x) p
def put (k : Bank) (p : Stmt) : Stmt := .push k (fun x=>x.getD false) p
def machine : Phase→Stmt
  | .take=>get .source (.branch Option.isSome (put .work (go .take)) (go .restore))
  | .restore=>get .work (.branch Option.isSome (put .source (put .out (go .restore))) (go .done))
  | .done=>.halt

def owners (s work out : List Bool) : Bank→List Bool
  | .source=>s | .work=>work | .out=>out
def cfg (p : Phase) (r : Reg) (s work out : List Bool) : Cfg :=
  ⟨some p,r,owners s work out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem takeStep (x : Bool) (s work out : List Bool) (r : Reg) :
    TM2.step machine (cfg .take r (x::s) work out)=some (cfg .take (some x) s (x::work) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem takeRun (s work out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) s.length (cfg .take r s work out)
      (cfg .take z [] (s.reverse++work) out) := by
  induction s generalizing r work with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::work) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (takeStep x xs work out r) hz⟩

set_option linter.unusedSimpArgs false in
private theorem restoreStep (x : Bool) (s work out : List Bool) (r : Reg) :
    TM2.step machine (cfg .restore r s (x::work) out)=
      some (cfg .restore (some x) (x::s) work (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreRun (s work out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) work.length (cfg .restore r s work out)
      (cfg .restore z (work.reverse++s) [] (work.reverse++out)) := by
  induction work generalizing r s out with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::s) (x::out) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreStep x s xs out r) hz⟩

theorem encoded_copy (s out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*s.length+3) (cfg .take r s [] out)
      ⟨none,none,owners s [] (s++out)⟩ := by
  obtain ⟨v₁,h₁⟩:=takeRun s [] out r
  simp only [List.append_nil] at h₁
  have h₂ : TM2.step machine (cfg .take v₁ [] s.reverse out)=some (cfg .restore none [] s.reverse out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  obtain ⟨v₃,h₃⟩:=restoreRun [] s.reverse out none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₃
  have h₄ : TM2.step machine (cfg .restore v₃ s [] (s++out))=some (cfg .done none s [] (s++out)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  have h₅ : TM2.step machine (cfg .done none s [] (s++out))=some ⟨none,none,owners s [] (s++out)⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)) (ticks_one h₅)
  convert ht using 1;omega

end SharpSparseBases.Algorithm.Binary.CompactCopy
