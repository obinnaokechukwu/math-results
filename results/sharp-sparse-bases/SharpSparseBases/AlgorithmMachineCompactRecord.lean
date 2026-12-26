module
public import SharpSparseBases.AlgorithmMachineCoeffLoad

/-! Physical cursor for a compact raw list of two-field records. All
consumed source bits including delimiters are retained on save. Both
fields are decoded by charged pushes; the save owner can later be
restored to the source (e.g. to repeat a factor for another query). -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactRecord
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
inductive Bank | source | save | first | second deriving DecidableEq, Repr, Fintype
inductive Field | first | second deriving DecidableEq, Repr, Fintype
inductive Phase | next | marker (f : Field) | bit (f : Field) | done (b : Bool) | restore | restored | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def slot : Field→Bank | .first=>.first | .second=>.second
def after : Field→Phase | .first=>.marker .second | .second=>.done true
def go (p : Phase) : Stmt := .goto fun _=>p
def get (k : Bank) (p : Stmt) : Stmt := .pop k (fun _ x=>x) p
def put (k : Bank) (p : Stmt) : Stmt := .push k (fun x=>x.getD false) p
def machine : Phase→Stmt
  | .next=>get .source (.branch Option.isSome (put .save (.goto fun x=>if x.getD false then .marker .first else .done false)) (go .error))
  | .marker f=>get .source (.branch Option.isSome (put .save (.goto fun x=>if x.getD false then .bit f else after f)) (go .error))
  | .bit f=>get .source (.branch Option.isSome (put .save (put (slot f) (go (.marker f)))) (go .error))
  | .done b=>.load (fun _=>some b) .halt
  | .restore=>get .save (.branch Option.isSome (put .source (go .restore)) (go .restored))
  | .restored | .error=>.halt

def owners (s save a b : List Bool) : Bank→List Bool
  | .source=>s | .save=>save | .first=>a | .second=>b
def cfg (p : Phase) (r : Reg) (s save a b : List Bool) : Cfg :=
  ⟨some p,r,owners s save a b⟩

def record (a b : List Bool) : List Bool :=
  true::(CoeffLoad.bitField a.reverse++CoeffLoad.bitField b.reverse)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem nextStep (x : Bool) (s save a b : List Bool) (r : Reg) :
    TM2.step machine (cfg .next r (x::s) save a b)=
      some (cfg (if x then .marker .first else .done false) (some x) s (x::save) a b) := by
  cases x <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem markerStep (f : Field) (x : Bool) (s save a b : List Bool) (r : Reg) :
    TM2.step machine (cfg (.marker f) r (x::s) save a b)=
      some (cfg (if x then .bit f else after f) (some x) s (x::save) a b) := by
  cases x <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  all_goals funext k;cases k <;> rfl

def addA (f : Field) (x : Bool) (a : List Bool) := if f=.first then x::a else a
def addB (f : Field) (x : Bool) (b : List Bool) := if f=.second then x::b else b

set_option linter.unusedSimpArgs false in
private theorem bitStep (f : Field) (x : Bool) (s save a b : List Bool) (r : Reg) :
    TM2.step machine (cfg (.bit f) r (x::s) save a b)=
      some (cfg (.marker f) (some x) s (x::save) (addA f x a) (addB f x b)) := by
  cases f <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,slot,addA,addB,Function.update]
  all_goals funext k;cases k <;> rfl

theorem field_run (f : Field) (word tail save a b : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*word.length+1)
      (cfg (.marker f) r (CoeffLoad.bitField word++tail) save a b)
      (cfg (after f) (some false) tail ((CoeffLoad.bitField word).reverse++save)
        (if f=.first then word.reverse++a else a) (if f=.second then word.reverse++b else b)) := by
  induction word generalizing save a b r with
  | nil=>
    have h:=ticks_one (markerStep f false tail save a b r)
    cases f <;> simpa [CoeffLoad.bitField] using h
  | cons x xs ih=>
    have h₁:=ticks_one (markerStep f true (x::(CoeffLoad.bitField xs++tail)) save a b r)
    have h₂:=ticks_one (bitStep f x (CoeffLoad.bitField xs++tail) (true::save) a b (some true))
    have h₃:=ih (x::true::save) (addA f x a) (addB f x b) (some x)
    have ht:=ticks_join (ticks_join h₁ h₂) h₃
    cases f <;> simpa [CoeffLoad.bitField,addA,addB,List.reverse_cons,List.append_assoc,Nat.mul_succ,
      show 1+1+(2*xs.length+1)=2*xs.length+2+1 by omega] using ht

theorem record_run (a b tail save : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*a.length+2*b.length+4)
      (cfg .next r (record a b++tail) save [] [])
      ⟨none,some true,owners tail ((record a b).reverse++save) a b⟩ := by
  have h₁:=ticks_one (nextStep true (CoeffLoad.bitField a.reverse++CoeffLoad.bitField b.reverse++tail) save [] [] r)
  have h₂:=field_run .first a.reverse (CoeffLoad.bitField b.reverse++tail) (true::save) [] [] (some true)
  simp only [after,reduceCtorEq,ite_true,ite_false,List.reverse_reverse,List.length_reverse,List.append_nil] at h₂
  have h₃:=field_run .second b.reverse tail ((CoeffLoad.bitField a.reverse).reverse++true::save) a [] (some false)
  simp only [after,reduceCtorEq,ite_true,ite_false,List.reverse_reverse,List.length_reverse,List.append_nil] at h₃
  have he : ((CoeffLoad.bitField b.reverse).reverse++((CoeffLoad.bitField a.reverse).reverse++true::save))=
      (record a b).reverse++save := by simp [record,List.reverse_cons,List.reverse_append,List.append_assoc]
  rw [he] at h₃
  have h₄ : TM2.step machine (cfg (.done true) (some false) tail ((record a b).reverse++save) a b)=
      some ⟨none,some true,owners tail ((record a b).reverse++save) a b⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join h₁ (by simpa [List.append_assoc] using h₂)) h₃) (ticks_one h₄)
  simpa [record,List.append_assoc,show 1+(2*a.length+1)+(2*b.length+1)+1=2*a.length+2*b.length+4 by omega] using ht

theorem record_end (tail save : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 2 (cfg .next r (false::tail) save [] [])
      ⟨none,some false,owners tail (false::save) [] []⟩ := by
  exact .cons (nextStep false tail save [] [] r) (.cons rfl (.nil _))

set_option linter.unusedSimpArgs false in
private theorem restoreStep (x : Bool) (s save a b : List Bool) (r : Reg) :
    TM2.step machine (cfg .restore r s (x::save) a b)=
      some (cfg .restore (some x) (x::s) save a b) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreRun (s save a b : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) save.length (cfg .restore r s save a b)
      (cfg .restore z (save.reverse++s) [] a b) := by
  induction save generalizing s r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::s) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreStep x s xs a b r) hz⟩

theorem restore_all (s save a b : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (save.length+2) (cfg .restore r s save a b)
      ⟨none,none,owners (save.reverse++s) [] a b⟩ := by
  obtain ⟨z,hz⟩:=restoreRun s save a b r
  have h₁ : TM2.step machine (cfg .restore z (save.reverse++s) [] a b)=
      some (cfg .restored none (save.reverse++s) [] a b) := by simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  have h₂ : TM2.step machine (cfg .restored none (save.reverse++s) [] a b)=
      some ⟨none,none,owners (save.reverse++s) [] a b⟩:=rfl
  exact ticks_join hz (.cons h₁ (.cons h₂ (.nil _)))

end SharpSparseBases.Algorithm.Binary.CompactRecord
