module
public import SharpSparseBases.AlgorithmMachineCompactRecord

/-! Read a unary odometer digit, preserving every bit on a saved prefix.
The used block is physically copied as unary conversion input; remaining
tokens are retained only in the saved original. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.OdometerRead
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
inductive Bank | source | save | used deriving DecidableEq, Repr, Fintype
inductive Phase | next | remaining | used | done (b : Bool) | restore | restored | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def get (k : Bank) (p : Stmt) : Stmt := .pop k (fun _ x=>x) p
def put (k : Bank) (p : Stmt) : Stmt := .push k (fun x=>x.getD false) p
def machine : Phase→Stmt
  | .next=>get .source (.branch Option.isSome (put .save (.goto fun x=>if x.getD false then .remaining else .done false)) (go .error))
  | .remaining=>get .source (.branch Option.isSome (put .save (.goto fun x=>if x.getD false then .remaining else .used)) (go .error))
  | .used=>get .source (.branch Option.isSome (put .save (.branch (fun x=>x.getD false) (put .used (go .used)) (go (.done true)))) (go .error))
  | .done b=>.load (fun _=>some b) .halt
  | .restore=>get .save (.branch Option.isSome (put .source (go .restore)) (go .restored))
  | .restored | .error=>.halt

def owners (source save used : List Bool) : Bank→List Bool
  | .source=>source | .save=>save | .used=>used
def cfg (p : Phase) (r : Reg) (source save used : List Bool) : Cfg :=
  ⟨some p,r,owners source save used⟩

def digit (a b : ℕ) : List Bool := true::(List.replicate a true++[false]++List.replicate b true++[false])

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem nextStep (x : Bool) (source save used : List Bool) (r : Reg) :
    TM2.step machine (cfg .next r (x::source) save used)=
      some (cfg (if x then .remaining else .done false) (some x) source (x::save) used) := by
  cases x <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem remStep (x : Bool) (source save used : List Bool) (r : Reg) :
    TM2.step machine (cfg .remaining r (x::source) save used)=
      some (cfg (if x then .remaining else .used) (some x) source (x::save) used) := by
  cases x <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem usedStep (x : Bool) (source save used : List Bool) (r : Reg) :
    TM2.step machine (cfg .used r (x::source) save used)=
      some (cfg (if x then .used else .done true) (some x) source (x::save) (if x then x::used else used)) := by
  cases x <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  all_goals funext k;cases k <;> rfl

theorem rem_run (n : ℕ) (source save used : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (n+1) (cfg .remaining r (List.replicate n true++false::source) save used)
      (cfg .used (some false) source (false::(List.replicate n true++save)) used) := by
  induction n generalizing save r with
  | zero=>exact ticks_one (remStep false source save used r)
  | succ n ih=>
    have ht:=Ticks.cons (remStep true (List.replicate n true++false::source) save used r) (ih (true::save) (some true))
    have hh : List.replicate (n+1) true++save=List.replicate n true++true::save:=by
      rw [List.replicate_succ',List.append_assoc];rfl
    rw [hh]
    simpa [List.replicate_succ] using ht

theorem used_run (n : ℕ) (source save used : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (n+1) (cfg .used r (List.replicate n true++false::source) save used)
      (cfg (.done true) (some false) source (false::(List.replicate n true++save)) (List.replicate n true++used)) := by
  induction n generalizing save used r with
  | zero=>exact ticks_one (usedStep false source save used r)
  | succ n ih=>
    have ht:=Ticks.cons (usedStep true (List.replicate n true++false::source) save used r)
      (ih (true::save) (true::used) (some true))
    have hh (x : List Bool) : List.replicate (n+1) true++x=List.replicate n true++true::x:=by
      rw [List.replicate_succ',List.append_assoc];rfl
    rw [hh save,hh used]
    simpa [List.replicate_succ] using ht

theorem digit_run (a b : ℕ) (tail save : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (a+b+4) (cfg .next r (digit a b++tail) save [])
      ⟨none,some true,owners tail ((digit a b).reverse++save) (List.replicate b true)⟩ := by
  have h₁:=ticks_one (nextStep true ((List.replicate a true++[false]++List.replicate b true++[false])++tail) save [] r)
  have h₂:=rem_run a (List.replicate b true++false::tail) (true::save) [] (some true)
  have h₃:=used_run b tail (false::(List.replicate a true++true::save)) [] (some false)
  have he : false::(List.replicate b true++false::(List.replicate a true++true::save))=
      (digit a b).reverse++save := by
    simp [digit,List.reverse_cons,List.reverse_append,List.append_assoc]
  rw [he] at h₃
  simp only [List.append_nil] at h₃
  have h₄ : TM2.step machine (cfg (.done true) (some false) tail ((digit a b).reverse++save) (List.replicate b true))=
      some ⟨none,some true,owners tail ((digit a b).reverse++save) (List.replicate b true)⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join h₁ (by simpa [List.append_assoc] using h₂)) h₃) (ticks_one h₄)
  simpa [digit,List.append_assoc,show 1+(a+1)+(b+1)+1=a+b+4 by omega] using ht

theorem digit_end (tail save : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 2 (cfg .next r (false::tail) save [])
      ⟨none,some false,owners tail (false::save) []⟩ :=
  .cons (nextStep false tail save [] r) (.cons rfl (.nil _))

set_option linter.unusedSimpArgs false in
private theorem restoreStep (x : Bool) (source save used : List Bool) (r : Reg) :
    TM2.step machine (cfg .restore r source (x::save) used)=
      some (cfg .restore (some x) (x::source) save used) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreRun (source save used : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) save.length (cfg .restore r source save used)
      (cfg .restore z (save.reverse++source) [] used) := by
  induction save generalizing source r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::source) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreStep x source xs used r) hz⟩

theorem restore_all (source save used : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (save.length+2) (cfg .restore r source save used)
      ⟨none,none,owners (save.reverse++source) [] used⟩ := by
  obtain ⟨z,hz⟩:=restoreRun source save used r
  have h₁ : TM2.step machine (cfg .restore z (save.reverse++source) [] used)=
      some (cfg .restored none (save.reverse++source) [] used) := by simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  have h₂ : TM2.step machine (cfg .restored none (save.reverse++source) [] used)=
      some ⟨none,none,owners (save.reverse++source) [] used⟩:=rfl
  exact ticks_join hz (.cons h₁ (.cons h₂ (.nil _)))

end SharpSparseBases.Algorithm.Binary.OdometerRead
