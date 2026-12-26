module
public import SharpSparseBases.AlgorithmMachineAddressTerm

/-! Actual per-term serialized input loader. Raw operand pair, unary
stride and binary multiplier are read by marker and bit. No addresses
or term scores are present in the input. Reverse literal bit fields are
pushed into their intended physical order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressQueueLoad
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

abbrev Bank := Option AddressTerm.Bank
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
inductive Field | raw | coeff deriving DecidableEq, Repr, Fintype
inductive Phase | next | marker (f : Field) | bit (f : Field) | width | ready | done | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def slot : Field→Bank
  | .raw=>some .raw | .coeff=>some .multiplier
def nextField : Field→Phase
  | .raw=>.width | .coeff=>.ready

def go (p : Phase) : Stmt := .goto fun _=>p
def get (p : Stmt) : Stmt := .pop none (fun _ x=>x) p
def machine : Phase→Stmt
  | .next=>get (.goto fun | some true=>.marker .raw | some false=>.done | none=>.error)
  | .marker f=>get (.goto fun | some true=>.bit f | some false=>nextField f | none=>.error)
  | .bit f=>get (.branch Option.isSome (.push (slot f) (fun x=>x.getD false) (go (.marker f))) (go .error))
  | .width=>get (.branch (fun x=>x==some true)
      (.push (some (.scan .stride)) (fun _=>false) (go .width))
      (.branch (fun x=>x==some false) (go (.marker .coeff)) (go .error)))
  | .ready=>.load (fun _=>some true) .halt
  | .done | .error=>.load (fun _=>some false) .halt

def owners (queue raw width coeff table out : List Bool) : Bank→List Bool
  | none=>queue
  | some .raw=>raw
  | some (.scan .stride)=>width
  | some .multiplier=>coeff
  | some (.scan .table)=>table
  | some .stream=>out
  | _=>[]

def cfg (p : Phase) (r : Reg) (queue raw width coeff table out : List Bool) : Cfg :=
 ⟨some p,r,owners queue raw width coeff table out⟩

def rawTerm (raw : List Bool) (w : ℕ) (coeff : List Bool) : List Bool :=
  true::(CoeffLoad.bitField raw.reverse++CoeffLoad.unaryField w++CoeffLoad.bitField coeff.reverse)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem nextStep (tail table out : List Bool) (r : Reg) :
    TM2.step machine (cfg .next r (true::tail) [] [] [] table out)=
      some (cfg (.marker .raw) (some true) tail [] [] [] table out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))

def addRaw (f : Field) (x : Bool) (raw : List Bool) : List Bool := if f=.raw then x::raw else raw
def addCoeff (f : Field) (x : Bool) (coeff : List Bool) : List Bool := if f=.coeff then x::coeff else coeff

set_option linter.unusedSimpArgs false in
private theorem bitStep (f : Field) (x : Bool) (queue raw w coeff table out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 2
      (cfg (.marker f) r (true::x::queue) raw w coeff table out)
      (cfg (.marker f) (some x) queue (addRaw f x raw) w (addCoeff f x coeff) table out) := by
  refine .cons (b:=cfg (.bit f) (some true) (x::queue) raw w coeff table out) ?_ (.cons ?_ (.nil _))
  · simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go,Function.update]
    funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))
  · cases f <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go,slot,addRaw,addCoeff,Function.update]
    all_goals funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))

set_option linter.unusedSimpArgs false in
private theorem fieldEnd (f : Field) (queue raw w coeff table out : List Bool) (r : Reg) :
    TM2.step machine (cfg (.marker f) r (false::queue) raw w coeff table out)=
      some (cfg (nextField f) (some false) queue raw w coeff table out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))

theorem fieldRun (f : Field) (word tail raw w coeff table out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*word.length+1)
      (cfg (.marker f) r (CoeffLoad.bitField word++tail) raw w coeff table out)
      (cfg (nextField f) (some false) tail
        (if f=.raw then word.reverse++raw else raw) w
        (if f=.coeff then word.reverse++coeff else coeff) table out) := by
  induction word generalizing raw coeff r with
  | nil=>
    have ht:=ticks_one (fieldEnd f tail raw w coeff table out r)
    cases f <;> simpa [CoeffLoad.bitField] using ht
  | cons x xs ih=>
    have ht:=ticks_join (bitStep f x (CoeffLoad.bitField xs++tail) raw w coeff table out r)
      (ih (addRaw f x raw) (addCoeff f x coeff) (some x))
    cases f <;> simpa [CoeffLoad.bitField,addRaw,addCoeff,List.reverse_cons,List.append_assoc,
      Nat.mul_succ,show 2+(2*xs.length+1)=2*xs.length+2+1 by omega] using ht

set_option linter.unusedSimpArgs false in
private theorem widthStep (queue raw w coeff table out : List Bool) (r : Reg) :
    TM2.step machine (cfg .width r (true::queue) raw w coeff table out)=
      some (cfg .width (some true) queue raw (false::w) coeff table out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))

set_option linter.unusedSimpArgs false in
private theorem widthEnd (queue raw w coeff table out : List Bool) (r : Reg) :
    TM2.step machine (cfg .width r (false::queue) raw w coeff table out)=
      some (cfg (.marker .coeff) (some false) queue raw w coeff table out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))

theorem widthRun (n : ℕ) (tail raw w coeff table out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (n+1)
      (cfg .width r (CoeffLoad.unaryField n++tail) raw w coeff table out)
      (cfg (.marker .coeff) (some false) tail raw (List.replicate n false++w) coeff table out) := by
  induction n generalizing w r with
  | zero=>exact ticks_one (widthEnd tail raw w coeff table out r)
  | succ n ih=>
    have ht:=Ticks.cons (widthStep (CoeffLoad.unaryField n++tail) raw w coeff table out r)
      (ih (false::w) (some true))
    rw [List.replicate_succ',List.append_assoc]
    simpa [CoeffLoad.unaryField,List.replicate_succ] using ht

theorem load_raw_term (raw : List Bool) (w : ℕ) (coeff tail table out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*raw.length+w+2*coeff.length+5)
      (cfg .next r (rawTerm raw w coeff++tail) [] [] [] table out)
      ⟨none,some true,owners tail raw (List.replicate w false) coeff table out⟩ := by
  have h₁:=ticks_one (nextStep (CoeffLoad.bitField raw.reverse++CoeffLoad.unaryField w++CoeffLoad.bitField coeff.reverse++tail) table out r)
  have h₂:=fieldRun .raw raw.reverse (CoeffLoad.unaryField w++CoeffLoad.bitField coeff.reverse++tail)
    [] [] [] table out (some true)
  simp only [reduceCtorEq,ite_true,ite_false,List.reverse_reverse,List.append_nil,List.length_reverse,nextField] at h₂
  have h₃:=widthRun w (CoeffLoad.bitField coeff.reverse++tail) raw [] [] table out (some false)
  simp only [List.append_nil] at h₃
  have h₄:=fieldRun .coeff coeff.reverse tail raw (List.replicate w false) [] table out (some false)
  simp only [reduceCtorEq,ite_true,ite_false,List.reverse_reverse,List.append_nil,List.length_reverse,nextField] at h₄
  have h₅ : TM2.step machine (cfg .ready (some false) tail raw (List.replicate w false) coeff table out)=
      some ⟨none,some true,owners tail raw (List.replicate w false) coeff table out⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h₁ (by simpa [List.append_assoc] using h₂)) h₃) h₄)
    (ticks_one h₅)
  simpa [rawTerm,List.append_assoc,show 1+(2*raw.length+1)+(w+1)+(2*coeff.length+1)+1=
    2*raw.length+w+2*coeff.length+5 by omega] using ht


theorem load_end (tail table out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 2 (cfg .next r (false::tail) [] [] [] table out)
      ⟨none,some false,owners tail [] [] [] table out⟩ := by
  refine .cons (b:=cfg .done (some false) tail [] [] [] table out) ?_ (.cons ?_ (.nil _))
  · simp [TM2.step,TM2.stepAux,machine,cfg,owners,get]
    funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))
  · rfl

end SharpSparseBases.Algorithm.Binary.AddressQueueLoad
