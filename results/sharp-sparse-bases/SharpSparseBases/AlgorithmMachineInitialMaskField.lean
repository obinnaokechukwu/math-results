module
public import SharpSparseBases.AlgorithmMachineStackLinker
public import SharpSparseBases.AlgorithmMachineProductTape
import Mathlib.Tactic

/-! Paid mask initialization from one actual unary field. Count tokens are
restored. Each input token contributes a literal mask bit; the first token
is skipped for the radix tail, yielding exactly max(n−1,0) false tokens.
No precomputed mask or radix words are supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.InitialMaskField
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
inductive Bank | input | saved | mask | radix
deriving DecidableEq,Repr,Fintype
inductive Phase | read (first:Bool) | restore | done
deriving DecidableEq,Repr,Fintype
instance : Inhabited Phase:=⟨.read true⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def go (q:Phase):Stmt:=.goto fun _=>q

def machine (b:Bool) : Phase→Stmt
  | .read first=>.pop .input (fun _ a=>a) (.branch Option.isSome
      (.push .saved (fun r=>r.getD false) (.push .mask (fun _=>b)
        (if first then go (.read false) else .push .radix (fun _=>false) (go (.read false)))))
      (go .restore))
  | .restore=>.pop .saved (fun _ a=>a) (.branch Option.isSome
      (.push .input (fun r=>r.getD false) (go .restore)) (go .done))
  | .done=>.halt

def owners (input saved mask radix:List Bool):Bank→List Bool
  | .input=>input | .saved=>saved | .mask=>mask | .radix=>radix
def cfg (p:Option Phase) (r:Register) (input saved mask radix:List Bool):Cfg:=⟨p,r,owners input saved mask radix⟩
def input (n:ℕ) (mask:List Bool):Cfg:=cfg (some (.read true)) none (List.replicate n true) [] mask []
def output (b:Bool) (n:ℕ) (mask:List Bool):Cfg:=cfg none none (List.replicate n true) [] (List.replicate n b++mask) (List.replicate (n-1) false)

set_option linter.unusedSimpArgs false in
theorem readStep (b first:Bool) (x:Bool) (xs s m r:List Bool) (reg:Register):
    TM2.step (machine b) (cfg (some (.read first)) reg (x::xs) s m r)=
      some (cfg (some (.read false)) (some x) xs (x::s) (b::m) (if first then r else false::r)):=by
  cases first <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update] <;> (funext k;cases k <;> rfl)

set_option linter.unusedSimpArgs false in
theorem readEnd (b first:Bool) (s m r:List Bool) (reg:Register):
    TM2.step (machine b) (cfg (some (.read first)) reg [] s m r)=
      some (cfg (some .restore) none [] s m r):=by
  cases first <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
theorem restoreStep (b x:Bool) (xs s m r:List Bool) (reg:Register):
    TM2.step (machine b) (cfg (some .restore) reg xs (x::s) m r)=
      some (cfg (some .restore) (some x) (x::xs) s m r):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem restoreEnd (b:Bool) (xs m r:List Bool) (reg:Register):
    TM2.step (machine b) (cfg (some .restore) reg xs [] m r)=
      some (cfg (some .done) none xs [] m r):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem readRun (b:Bool) (n:ℕ) (s m r:List Bool) (reg:Register):
    Ticks (TM2.step (machine b)) (n+1) (cfg (some (.read false)) reg (List.replicate n true) s m r)
      (cfg (some .restore) none [] (List.replicate n true++s) (List.replicate n b++m) (List.replicate n false++r)):=by
  induction n generalizing s m r reg with
  | zero=>exact ticks_one (readEnd b false s m r reg)
  | succ n ih=>
    have ht:=ticks_one (readStep b false true (List.replicate n true) s m r reg)
    have h:=ticks_join ht (ih (true::s) (b::m) (false::r) (some true))
    have e (x:Bool) (l:List Bool):List.replicate n x++x::l=List.replicate (n+1) x++l:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [e true s,e b m,e false r] at h
    simpa only [List.replicate_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem restoreRun (b:Bool) (n:ℕ) (xs m r:List Bool) (reg:Register):
    Ticks (TM2.step (machine b)) (n+1) (cfg (some .restore) reg xs (List.replicate n true) m r)
      (cfg (some .done) none (List.replicate n true++xs) [] m r):=by
  induction n generalizing xs reg with
  | zero=>exact ticks_one (restoreEnd b xs m r reg)
  | succ n ih=>
    have h:=ticks_join (ticks_one (restoreStep b true xs (List.replicate n true) m r reg)) (ih (true::xs) (some true))
    have e:List.replicate n true++true::xs=List.replicate (n+1) true++xs:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [e] at h
    simpa only [List.replicate_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem encoded (b:Bool) (n:ℕ) (m:List Bool):
    Ticks (TM2.step (machine b)) (2*n+3) (input n m) (output b n m):=by
  cases n with
  | zero=>
    have h:=ticks_join (ticks_one (readEnd b true [] m [] none)) (ticks_one (restoreEnd b [] m [] none))
    have hl:Ticks (TM2.step (machine b)) 1 (cfg (some .done) none [] [] m []) (output b 0 m):=ticks_one rfl
    have hh:=ticks_join h hl
    exact hh
  | succ n=>
    have h1:=ticks_one (readStep b true true (List.replicate n true) [] m [] none)
    have h2:=readRun b n [true] (b::m) [] (some true)
    have h3:=restoreRun b (n+1) [] (List.replicate (n+1) b++m) (List.replicate n false) none
    simp only [List.append_nil] at h3
    have e (x:Bool) (l:List Bool):List.replicate n x++x::l=List.replicate (n+1) x++l:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [e true [],e b m,List.append_nil,List.append_nil] at h2
    have h:=ticks_join (ticks_join h1 h2) h3
    have h4:Ticks (TM2.step (machine b)) 1 (cfg (some .done) none (List.replicate (n+1) true) [] (List.replicate (n+1) b++m) (List.replicate n false)) (output b (n+1) m):=ticks_one rfl
    have h5:=ticks_join h h4
    convert h5 using 1 <;> simp [input,List.replicate_succ]
    omega

theorem stack_calls (b:Bool) (p:Phase):stackCalls (machine b p)≤4:=by
  cases p with
  | read first=>cases first <;> cases b <;> decide
  | restore=>cases b <;> decide
  | done=>cases b <;> decide
end SharpSparseBases.Algorithm.Binary.InitialMaskField
