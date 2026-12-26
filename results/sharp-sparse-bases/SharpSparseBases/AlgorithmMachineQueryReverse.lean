module
public import SharpSparseBases.AlgorithmMachineKeyFlatten

/-! Physical reverse of a flattened marked query record, followed by
removing its actual record marker. The resulting degree word is in the
low-to-high order required by AddressScan. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.QueryReverse
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
inductive Bank | rev | query deriving DecidableEq, Repr, Fintype
inductive Phase | move | strip | done | error deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .move=>.pop .rev (fun _ x=>x) (.branch Option.isSome (.push .query (fun x=>x.getD false) (go .move)) (go .strip))
  | .strip=>.pop .query (fun _ x=>x) (.goto fun | some true=>.done | _=>.error)
  | .done | .error=>.halt
def owners (rev query : List Bool) : Bank→List Bool
  | .rev=>rev | .query=>query
def cfg (p : Phase) (r : Reg) (rev query : List Bool) : Cfg := ⟨some p,r,owners rev query⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem moveStep (x : Bool) (rev query : List Bool) (r : Reg) :
    TM2.step machine (cfg .move r (x::rev) query)=some (cfg .move (some x) rev (x::query)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

private theorem moveRun (rev query : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) rev.length (cfg .move r rev query)
      (cfg .move z [] (rev.reverse++query)) := by
  induction rev generalizing query r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::query) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (moveStep x xs query r) hz⟩

theorem encoded_reverse (query : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (query.length+4)
      (cfg .move r (true::query).reverse [])
      ⟨none,some true,owners [] query⟩ := by
  obtain ⟨z,hz⟩:=moveRun (true::query).reverse [] r
  simp only [List.length_reverse,List.length_cons,List.reverse_reverse,List.append_nil] at hz
  have h₁ : TM2.step machine (cfg .move z [] (true::query))=some (cfg .strip none [] (true::query)):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
  have h₂ : TM2.step machine (cfg .strip none [] (true::query))=some (cfg .done (some true) [] query):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    funext k;cases k <;> rfl
  have h₃ : TM2.step machine (cfg .done (some true) [] query)=some ⟨none,some true,owners [] query⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join hz (ticks_one h₁)) (ticks_one h₂)) (ticks_one h₃)
  convert ht using 1

end SharpSparseBases.Algorithm.Binary.QueryReverse
