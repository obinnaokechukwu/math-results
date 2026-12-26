module
public import SharpSparseBases.AlgorithmMachineCompactRecord

/-! Actual two-field compact monomial record emission. The first field
is a canonical marked degree, the second is a low-first binary weight;
the compact record's second payload is high-first as required by
CompactEntry. The entire reversed record is prepended to an aggregate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedMonoEmit
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
inductive Bank | degree | coeff | work | out deriving DecidableEq, Repr, Fintype
inductive Phase | reverse | start | first | second | done deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def get (k : Bank) (p : Stmt) : Stmt := .pop k (fun _ x=>x) p
def put (k : Bank) (p : Stmt) : Stmt := .push k (fun x=>x.getD false) p
def machine : Phase→Stmt
  | .reverse=>get .degree (.branch Option.isSome (put .work (go .reverse)) (go .start))
  | .start=>.push .out (fun _=>true) (go .first)
  | .first=>get .work (.branch Option.isSome (.push .out (fun _=>true) (put .out (go .first)))
      (.push .out (fun _=>false) (go .second)))
  | .second=>get .coeff (.branch Option.isSome (.push .out (fun _=>true) (put .out (go .second)))
      (.push .out (fun _=>false) (go .done)))
  | .done=>.halt
def owners (degree coeff work out : List Bool) : Bank→List Bool
  | .degree=>degree | .coeff=>coeff | .work=>work | .out=>out
def cfg (p : Phase) (r : Reg) (degree coeff work out : List Bool) : Cfg:=⟨some p,r,owners degree coeff work out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem reverseStep (x : Bool) (degree coeff work out : List Bool) (r : Reg) :
    TM2.step machine (cfg .reverse r (x::degree) coeff work out)=
      some (cfg .reverse (some x) degree coeff (x::work) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl
private theorem reverse_run (degree coeff work out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) degree.length (cfg .reverse r degree coeff work out)
      (cfg .reverse z [] coeff (degree.reverse++work) out) := by
  induction degree generalizing work r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::work) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (reverseStep x xs coeff work out r) hz⟩

set_option linter.unusedSimpArgs false in
private theorem firstStep (x : Bool) (coeff work out : List Bool) (r : Reg) :
    TM2.step machine (cfg .first r [] coeff (x::work) out)=
      some (cfg .first (some x) [] coeff work (x::true::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem firstEnd (coeff out : List Bool) (r : Reg) :
    TM2.step machine (cfg .first r [] coeff [] out)=
      some (cfg .second none [] coeff [] (false::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

theorem first_run (coeff work out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (work.length+1) (cfg .first r [] coeff work out)
      (cfg .second none [] coeff [] ((CoeffLoad.bitField work).reverse++out)) := by
  induction work generalizing out r with
  | nil=>exact ticks_one (firstEnd coeff out r)
  | cons x xs ih=>simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc] using Ticks.cons (firstStep x coeff xs out r) (ih (x::true::out) (some x))

set_option linter.unusedSimpArgs false in
private theorem secondStep (x : Bool) (coeff out : List Bool) (r : Reg) :
    TM2.step machine (cfg .second r [] (x::coeff) [] out)=
      some (cfg .second (some x) [] coeff [] (x::true::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem secondEnd (out : List Bool) (r : Reg) :
    TM2.step machine (cfg .second r [] [] [] out)=
      some (cfg .done none [] [] [] (false::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

theorem second_run (coeff out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (coeff.length+1) (cfg .second r [] coeff [] out)
      (cfg .done none [] [] [] ((CoeffLoad.bitField coeff).reverse++out)) := by
  induction coeff generalizing out r with
  | nil=>exact ticks_one (secondEnd out r)
  | cons x xs ih=>simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc] using Ticks.cons (secondStep x xs out r) (ih (x::true::out) (some x))

theorem encoded_monomial (degree coeff out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*degree.length+coeff.length+5)
      (cfg .reverse r degree coeff [] out)
      ⟨none,none,owners [] [] [] ((CompactRecord.record degree coeff.reverse).reverse++out)⟩ := by
  obtain ⟨z,h₁⟩:=reverse_run degree coeff [] out r
  simp only [List.append_nil] at h₁
  have h₂ : TM2.step machine (cfg .reverse z [] coeff degree.reverse out)=some (cfg .start none [] coeff degree.reverse out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  have h₃ : TM2.step machine (cfg .start none [] coeff degree.reverse out)=some (cfg .first none [] coeff degree.reverse (true::out)):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
    funext k;cases k <;> rfl
  have h₄:=first_run coeff degree.reverse (true::out) none
  simp only [List.length_reverse] at h₄
  have h₅:=second_run coeff ((CoeffLoad.bitField degree.reverse).reverse++true::out) none
  have he : (CoeffLoad.bitField coeff).reverse++((CoeffLoad.bitField degree.reverse).reverse++true::out)=
      (CompactRecord.record degree coeff.reverse).reverse++out := by
    simp [CompactRecord.record,List.reverse_cons,List.reverse_append,List.append_assoc]
  rw [he] at h₅
  have h₆ : TM2.step machine (cfg .done none [] [] [] ((CompactRecord.record degree coeff.reverse).reverse++out))=
      some ⟨none,none,owners [] [] [] ((CompactRecord.record degree coeff.reverse).reverse++out)⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) (ticks_one h₃)) h₄) h₅) (ticks_one h₆)
  convert ht using 1;omega

end SharpSparseBases.Algorithm.Binary.WeightedMonoEmit
