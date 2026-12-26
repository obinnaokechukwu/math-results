module
public import SharpSparseBases.AlgorithmMachineCoeffRestart

/-! # Physically encoded prepared coefficient-term stream.
A term carries unary skip and width tags followed by the marked binary
coefficient bits. Each token and bit is read from an existing stream,
and the multiplication coefficient is placed in reverse order as required.
No arbitrary-word operation is part of one transition. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoeffLoad
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | core (k : CoeffTerm.Bank) | stream
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | next | skip | width | marker | bit | ready | done | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def go (p : Phase) : Stmt := .goto fun _=>p
def pull (q : Register→Phase) : Stmt := .pop .stream (fun _ x=>x) (.goto q)
def machine : Phase→Stmt
  | .next=>pull fun | some true=>.skip | some false=>.done | none=>.error
  | .skip=>.pop .stream (fun _ x=>x) (.branch (fun x=>x==some true)
      (.push (.core .skip) (fun _=>false) (go .skip))
      (.branch (fun x=>x==some false) (go .width) (go .error)))
  | .width=>.pop .stream (fun _ x=>x) (.branch (fun x=>x==some true)
      (.push (.core .width) (fun _=>false) (go .width))
      (.branch (fun x=>x==some false) (go .marker) (go .error)))
  | .marker=>pull fun | some true=>.bit | some false=>.ready | none=>.error
  | .bit=>.pop .stream (fun _ x=>x) (.branch Option.isSome
      (.push (.core (.mulAdd (.mul .multiplier))) (fun x=>x.getD false) (go .marker))
      (go .error))
  | .ready=>.load (fun _=>some true) .halt
  | .done | .error=>.load (fun _=>some false) .halt

def unaryField (n : ℕ) : List Bool := List.replicate n true++[false]
def bitField : List Bool→List Bool
  | []=>[false]
  | x::xs=>true::x::bitField xs

def packet (skip width : ℕ) (word : List Bool) : List Bool :=
  true::(unaryField skip++unaryField width++bitField word)

def coreOwners (row running skip width coeff : List Bool) : ∀ k : CoeffTerm.Bank,List (CoeffTerm.Alphabet k)
  | .row=>row
  | .skip=>skip
  | .width=>width
  | .mulAdd .running=>running
  | .mulAdd (.mul .multiplier)=>coeff
  | _=>[]

def owners (row running skip width coeff stream : List Bool) : ∀ k : Bank,List (Alphabet k)
  | .core k=>coreOwners row running skip width coeff k
  | .stream=>stream

def cfg (p : Option Phase) (r : Register) (row running skip width coeff stream : List Bool) : Cfg :=
  ⟨p,r,owners row running skip width coeff stream⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem nextStep (row running tail : List Bool) (r : Register) :
    TM2.step machine (cfg (some .next) r row running [] [] [] (true::tail)) =
      some (cfg (some .skip) (some true) row running [] [] [] tail) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pull,go,Function.update]
  funext k
  cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem skipStep (row running skip width coeff tail : List Bool) (r : Register) :
    TM2.step machine (cfg (some .skip) r row running skip width coeff (true::tail)) =
      some (cfg (some .skip) (some true) row running (false::skip) width coeff tail) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,coreOwners,go,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> first | rfl | (rename_i w;cases w <;> rfl)))

set_option linter.unusedSimpArgs false in
private theorem skipEnd (row running skip width coeff tail : List Bool) (r : Register) :
    TM2.step machine (cfg (some .skip) r row running skip width coeff (false::tail)) =
      some (cfg (some .width) (some false) row running skip width coeff tail) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,coreOwners,go,Function.update]
  funext k
  cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem widthStep (row running skip width coeff tail : List Bool) (r : Register) :
    TM2.step machine (cfg (some .width) r row running skip width coeff (true::tail)) =
      some (cfg (some .width) (some true) row running skip (false::width) coeff tail) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,coreOwners,go,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> first | rfl | (rename_i w;cases w <;> rfl)))

set_option linter.unusedSimpArgs false in
private theorem widthEnd (row running skip width coeff tail : List Bool) (r : Register) :
    TM2.step machine (cfg (some .width) r row running skip width coeff (false::tail)) =
      some (cfg (some .marker) (some false) row running skip width coeff tail) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,coreOwners,go,Function.update]
  funext k
  cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem markerStep (row running skip width coeff tail : List Bool) (r : Register) :
    TM2.step machine (cfg (some .marker) r row running skip width coeff (true::tail)) =
      some (cfg (some .bit) (some true) row running skip width coeff tail) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pull,go,Function.update]
  funext k
  cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem bitStep (row running skip width coeff tail : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .bit) r row running skip width coeff (a::tail)) =
      some (cfg (some .marker) (some a) row running skip width (a::coeff) tail) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,coreOwners,go,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> first | rfl | (rename_i w;cases w <;> rfl)))

set_option linter.unusedSimpArgs false in
private theorem markerEnd (row running skip width coeff tail : List Bool) (r : Register) :
    TM2.step machine (cfg (some .marker) r row running skip width coeff (false::tail)) =
      some (cfg (some .ready) (some false) row running skip width coeff tail) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pull,go,Function.update]
  funext k
  cases k <;> rfl

private theorem readyEnd (row running skip width coeff tail : List Bool) (r : Register) :
    TM2.step machine (cfg (some .ready) r row running skip width coeff tail) =
      some (cfg none (some true) row running skip width coeff tail) := rfl

private theorem replicateFalse_cons (n : ℕ) (l : List Bool) :
    List.replicate n false++false::l=false::(List.replicate n false++l) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [List.replicate_succ,List.cons_append,ih]

theorem skipRun (n : ℕ) (row running skip width coeff tail : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) n
      (cfg (some .skip) r row running skip width coeff (List.replicate n true++tail))
      (cfg (some .skip) r' row running (List.replicate n false++skip) width coeff tail) := by
  induction n generalizing r skip with
  | zero=>exact ⟨r,.nil _⟩
  | succ n ih=>
    obtain ⟨r',ht⟩:=ih (false::skip) (some true)
    have hs:=Ticks.cons (skipStep row running skip width coeff (List.replicate n true++tail) r) ht
    refine ⟨r',?_⟩
    rw [replicateFalse_cons] at hs
    simpa [List.replicate_succ] using hs

theorem widthRun (n : ℕ) (row running skip width coeff tail : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) n
      (cfg (some .width) r row running skip width coeff (List.replicate n true++tail))
      (cfg (some .width) r' row running skip (List.replicate n false++width) coeff tail) := by
  induction n generalizing r width with
  | zero=>exact ⟨r,.nil _⟩
  | succ n ih=>
    obtain ⟨r',ht⟩:=ih (false::width) (some true)
    have hs:=Ticks.cons (widthStep row running skip width coeff (List.replicate n true++tail) r) ht
    refine ⟨r',?_⟩
    rw [replicateFalse_cons] at hs
    simpa [List.replicate_succ] using hs

theorem wordRun (word : List Bool) (row running skip width coeff tail : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) (2*word.length)
      (cfg (some .marker) r row running skip width coeff (bitField word++tail))
      (cfg (some .marker) r' row running skip width (word.reverse++coeff) (false::tail)) := by
  induction word generalizing r coeff with
  | nil=>exact ⟨r,.nil _⟩
  | cons a word ih=>
    obtain ⟨r',ht⟩:=ih (a::coeff) (some a)
    have hs:=Ticks.cons (markerStep row running skip width coeff (a::(bitField word++tail)) r)
      (Ticks.cons (bitStep row running skip width coeff (bitField word++tail) a (some true)) ht)
    refine ⟨r',?_⟩
    rw [show 2*(a::word).length=2*word.length+1+1 by simp;omega]
    simpa [bitField,List.reverse_cons,List.append_assoc] using hs

theorem load_packet (skip width : ℕ) (word row running tail : List Bool) (r : Register) :
    Ticks (TM2.step machine) (skip+width+2*word.length+5)
      (cfg (some .next) r row running [] [] [] (packet skip width word++tail))
      (cfg none (some true) row running (RowLookup.tokens skip) (RowLookup.tokens width) word.reverse tail) := by
  let s:=RowLookup.tokens skip
  let w:=RowLookup.tokens width
  let rest:=unaryField width++bitField word++tail
  have h₁:=ticks_one (nextStep row running (unaryField skip++rest) r)
  obtain ⟨r₂,h₂⟩:=skipRun skip row running [] [] [] (false::rest) (some true)
  simp only [List.append_nil] at h₂
  have h₃:=ticks_one (skipEnd row running s [] [] rest r₂)
  obtain ⟨r₄,h₄⟩:=widthRun width row running s [] [] (false::(bitField word++tail)) (some false)
  simp only [List.append_nil] at h₄
  have h₅:=ticks_one (widthEnd row running s w [] (bitField word++tail) r₄)
  obtain ⟨r₆,h₆⟩:=wordRun word row running s w [] tail (some false)
  simp only [List.append_nil] at h₆
  have h₇:=ticks_one (markerEnd row running s w word.reverse tail r₆)
  have h₈:=ticks_one (readyEnd row running s w word.reverse tail (some false))
  have h₂' : Ticks (TM2.step machine) skip
      (cfg (some .skip) (some true) row running [] [] [] (unaryField skip++rest))
      (cfg (some .skip) r₂ row running s [] [] (false::rest)) := by
    simpa only [unaryField,List.append_assoc,List.singleton_append,s,RowLookup.tokens] using h₂
  have h₄' : Ticks (TM2.step machine) width
      (cfg (some .width) (some false) row running s [] [] rest)
      (cfg (some .width) r₄ row running s w [] (false::(bitField word++tail))) := by
    simpa only [unaryField,rest,List.append_assoc,List.singleton_append,w,RowLookup.tokens] using h₄
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join
    (ticks_join (ticks_join h₁ h₂') h₃) h₄') h₅) h₆) h₇) h₈
  rw [show skip+width+2*word.length+5=1+skip+1+width+1+2*word.length+1+1 by omega]
  simpa [packet,rest,List.append_assoc] using ht

end SharpSparseBases.Algorithm.Binary.CoeffLoad
