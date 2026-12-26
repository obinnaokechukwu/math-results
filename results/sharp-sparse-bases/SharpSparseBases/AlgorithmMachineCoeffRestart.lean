module
public import SharpSparseBases.AlgorithmMachineCoeffTermFrame

/-! # Physically charged restart after a coefficient term.
The multiplication factor left in the child is drained bit by bit.
The accumulated result is reversed twice into the next running sum
owner; all other banks remain unchanged, including the previous row. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoeffRestart
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
abbrev Bank := CoeffTerm.Bank
abbrev Alphabet := CoeffTerm.Alphabet
abbrev Register := Option Bool
inductive Phase | drop | take | restore | done
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .drop=>.pop (.mulAdd (.mul .factor)) (fun _ x=>x)
    (.branch Option.isSome (go .drop) (go .take))
  | .take=>.pop (.mulAdd .result) (fun _ x=>x)
    (.branch Option.isSome (.push .work (fun x=>x.getD false) (go .take)) (go .restore))
  | .restore=>.pop .work (fun _ x=>x)
    (.branch Option.isSome (.push (.mulAdd .running) (fun x=>x.getD false) (go .restore)) (go .done))
  | .done=>.halt

def owners (row factor result work running : List Bool) : ∀ k : Bank,List (Alphabet k)
  | .row=>row
  | .mulAdd (.mul .factor)=>factor
  | .mulAdd .result=>result
  | .work=>work
  | .mulAdd .running=>running
  | _=>[]

def cfg (p : Option Phase) (r : Register) (row factor result work running : List Bool) : Cfg :=
  ⟨p,r,owners row factor result work running⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem dropStep (row f result work running : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .drop) r row (a::f) result work running) =
      some (cfg (some .drop) (some a) row f result work running) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext b
  cases b <;> first | rfl | (rename_i k;cases k <;> first | rfl | (rename_i j;cases j <;> rfl))

set_option linter.unusedSimpArgs false in
private theorem dropEnd (row result work running : List Bool) (r : Register) :
    TM2.step machine (cfg (some .drop) r row [] result work running) =
      some (cfg (some .take) none row [] result work running) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem takeStep (row result work running : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .take) r row [] (a::result) work running) =
      some (cfg (some .take) (some a) row [] result (a::work) running) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext b
  cases b <;> first | rfl | (rename_i k;cases k <;> first | rfl | (rename_i j;cases j <;> rfl))

set_option linter.unusedSimpArgs false in
private theorem takeEnd (row work running : List Bool) (r : Register) :
    TM2.step machine (cfg (some .take) r row [] [] work running) =
      some (cfg (some .restore) none row [] [] work running) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem restoreStep (row work running : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .restore) r row [] [] (a::work) running) =
      some (cfg (some .restore) (some a) row [] [] work (a::running)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext b
  cases b <;> first | rfl | (rename_i k;cases k <;> first | rfl | (rename_i j;cases j <;> rfl))

set_option linter.unusedSimpArgs false in
private theorem restoreEnd (row running : List Bool) (r : Register) :
    TM2.step machine (cfg (some .restore) r row [] [] [] running) =
      some (cfg (some .done) none row [] [] [] running) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

private theorem haltStep (row running : List Bool) :
    TM2.step machine (cfg (some .done) none row [] [] [] running) =
      some (cfg none none row [] [] [] running) := rfl

theorem dropRun (row f result work running : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) f.length
      (cfg (some .drop) r row f result work running)
      (cfg (some .drop) r' row [] result work running) := by
  induction f generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons a f ih=>
    obtain ⟨r',ht⟩:=ih (some a)
    exact ⟨r',Ticks.cons (dropStep row f result work running a r) ht⟩

theorem takeRun (row result work running : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) result.length
      (cfg (some .take) r row [] result work running)
      (cfg (some .take) r' row [] [] (result.reverse++work) running) := by
  induction result generalizing r work with
  | nil=>exact ⟨r,.nil _⟩
  | cons a result ih=>
    obtain ⟨r',ht⟩:=ih (a::work) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using
      (Ticks.cons (takeStep row result work running a r) ht)⟩

theorem restoreRun (row work running : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) work.length
      (cfg (some .restore) r row [] [] work running)
      (cfg (some .restore) r' row [] [] [] (work.reverse++running)) := by
  induction work generalizing r running with
  | nil=>exact ⟨r,.nil _⟩
  | cons a work ih=>
    obtain ⟨r',ht⟩:=ih (a::running) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using
      (Ticks.cons (restoreStep row work running a r) ht)⟩

theorem restart_run (row f result : List Bool) (r : Register) :
    Ticks (TM2.step machine) (f.length+2*result.length+4)
      (cfg (some .drop) r row f result [] [])
      (cfg none none row [] [] [] result) := by
  obtain ⟨r₁,h₁⟩:=dropRun row f result [] [] r
  have h₂:=ticks_one (dropEnd row result [] [] r₁)
  obtain ⟨r₃,h₃⟩:=takeRun row result [] [] none
  simp only [List.append_nil] at h₃
  have h₄:=ticks_one (takeEnd row result.reverse [] r₃)
  obtain ⟨r₅,h₅⟩:=restoreRun row result.reverse [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₅
  have h₆:=ticks_one (restoreEnd row result r₅)
  have h₇:=ticks_one (haltStep row result)
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆) h₇
  rw [show f.length+2*result.length+4=f.length+1+result.length+1+result.length+1+1 by omega]
  exact ht

theorem afterTerm_owners (w c a v : ℕ) (pre tail : List Bool) :
    CoeffTerm.afterTerm w c a v pre tail =
      owners (pre++bits w v++tail) (bits w v) (bits w (c*v+a)) [] [] := by
  funext b
  cases b <;> first | rfl | (rename_i k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i l;cases l <;> rfl)))

theorem restart_afterTerm (w c a v : ℕ) (pre tail : List Bool) (r : Register) :
    Ticks (TM2.step machine) (3*w+4) ⟨some .drop,r,CoeffTerm.afterTerm w c a v pre tail⟩
      (cfg none none (pre++bits w v++tail) [] [] [] (bits w (c*v+a))) := by
  rw [afterTerm_owners]
  have ht:=restart_run (pre++bits w v++tail) (bits w v) (bits w (c*v+a)) r
  simp only [bits_length] at ht
  rw [show 3*w+4=w+2*w+4 by omega]
  exact ht

end SharpSparseBases.Algorithm.Binary.CoeffRestart
