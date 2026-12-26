module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler

/-! Actual unary-length field parser. Reads exactly length bits from a
raw serial stream, with physically preserved suffix and output either in
LSB-first or reverse order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FieldParse
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | stream | count | rev | out
deriving DecidableEq, Repr, Fintype
inductive Phase | length (reverse:Bool) | next (reverse:Bool) | bit (reverse:Bool) | drain | done | error
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def wire (xs:List Bool):List Bool:=List.replicate xs.length true++false::xs
def go (q:Phase):Stmt:=.goto fun _=>q
def machine : Phase→Stmt
  | .length reverse=>.pop .stream (fun _ b=>b) (.branch (·=some true)
      (.push .count (fun _=>true) (go (.length reverse)))
      (.branch (·=some false) (go (.next reverse)) (go .error)))
  | .next reverse=>.pop .count (fun _ b=>b) (.branch Option.isSome
      (go (.bit reverse)) (go (if reverse then .done else .drain)))
  | .bit reverse=>.pop .stream (fun _ b=>b) (.branch Option.isSome
      (.push .rev (fun b=>b.getD false) (go (.next reverse))) (go .error))
  | .drain=>.pop .rev (fun _ b=>b) (.branch Option.isSome
      (.push .out (fun b=>b.getD false) (go .drain)) (go .done))
  | .done|.error=>.halt

def owners (stream count rev out:List Bool):∀ k:Bank,List (Alphabet k)
  | .stream=>stream | .count=>count | .rev=>rev | .out=>out
def cfg (p:Option Phase) (r:Register) (stream count rev out:List Bool):Cfg:=⟨p,r,owners stream count rev out⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤2 := by
  cases p with
  | length b=>cases b <;> decide
  | next b=>cases b <;> decide
  | bit b=>cases b <;> decide
  | drain=>decide
  | done=>decide
  | error=>decide

set_option linter.unusedSimpArgs false in
private theorem lenStep (b:Bool) (stream count rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.length b)) r (true::stream) count rev out)=
      some (cfg (some (.length b)) (some true) stream (true::count) rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem lenEnd (b:Bool) (stream count rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.length b)) r (false::stream) count rev out)=
      some (cfg (some (.next b)) (some false) stream count rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem nextStep (b:Bool) (stream count rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.next b)) r stream (true::count) rev out)=
      some (cfg (some (.bit b)) (some true) stream count rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem bitStep (b x:Bool) (stream count rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.bit b)) r (x::stream) count rev out)=
      some (cfg (some (.next b)) (some x) stream count (x::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem nextEnd (b:Bool) (stream rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.next b)) r stream [] rev out)=
      some (cfg (some (if b then .done else .drain)) none stream [] rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem drainStep (x:Bool) (stream rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some .drain) r stream [] (x::rev) out)=
      some (cfg (some .drain) (some x) stream [] rev (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem drainEnd (stream out:List Bool) (r:Register) :
    TM2.step machine (cfg (some .drain) r stream [] [] out)=
      some (cfg (some .done) none stream [] [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

private theorem haltStep (stream rev out:List Bool) :
    TM2.step machine (cfg (some .done) none stream [] rev out)=
      some (cfg none none stream [] rev out) := rfl

theorem lenRun (b:Bool) (n:ℕ) (stream count rev out:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) n
      (cfg (some (.length b)) r (List.replicate n true++stream) count rev out)
      (cfg (some (.length b)) z stream (List.replicate n true++count) rev out) := by
  induction n generalizing count r with
  | zero=>exact ⟨r,.nil _⟩
  | succ n ih=>
    obtain ⟨z,hz⟩:=ih (true::count) (some true)
    refine ⟨z,?_⟩
    have h:=Ticks.cons (lenStep b (List.replicate n true++stream) count rev out r) hz
    have he : List.replicate n true++true::count=List.replicate (n+1) true++count := by rw [List.replicate_succ',List.append_assoc]; rfl
    rw [he] at h
    simpa [List.replicate_succ] using h

theorem bitRun (b:Bool) (xs tail rev out:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) (2*xs.length)
      (cfg (some (.next b)) r (xs++tail) (List.replicate xs.length true) rev out)
      (cfg (some (.next b)) z tail [] (xs.reverse++rev) out) := by
  induction xs generalizing rev r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::rev) (some x)
    have h1:=ticks_one (nextStep b (x::(xs++tail)) (List.replicate xs.length true) rev out r)
    have h2:=ticks_one (bitStep b x (xs++tail) (List.replicate xs.length true) rev out (some true))
    exact ⟨z,by simpa [List.replicate_succ,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ticks_join (ticks_join h1 h2) hz⟩

theorem drainRun (rev tail out:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) rev.length (cfg (some .drain) r tail [] rev out)
      (cfg (some .drain) z tail [] [] (rev.reverse++out)) := by
  induction rev generalizing out r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x rev ih=>
    obtain ⟨z,hz⟩:=ih (x::out) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (drainStep x tail rev out r) hz⟩

theorem encoded_reverse_field (xs tail:List Bool) (r:Register) :
    Ticks (TM2.step machine) (3*xs.length+3)
      (cfg (some (.length true)) r (wire xs++tail) [] [] [])
      (cfg none none tail [] xs.reverse []) := by
  obtain ⟨r1,h1⟩:=lenRun true xs.length (false::(xs++tail)) [] [] [] r
  simp only [List.append_nil] at h1
  have h2:=ticks_one (lenEnd true (xs++tail) (List.replicate xs.length true) [] [] r1)
  obtain ⟨r3,h3⟩:=bitRun true xs tail [] [] (some false)
  simp only [List.append_nil] at h3
  have h4:=ticks_one (nextEnd true tail xs.reverse [] r3)
  have h5:=ticks_one (haltStep tail xs.reverse [])
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5
  rw [show 3*xs.length+3=xs.length+1+2*xs.length+1+1 by omega]
  simpa [wire,List.append_assoc] using ht

theorem encoded_forward_field (xs tail:List Bool) (r:Register) :
    Ticks (TM2.step machine) (4*xs.length+4)
      (cfg (some (.length false)) r (wire xs++tail) [] [] [])
      (cfg none none tail [] [] xs) := by
  obtain ⟨r1,h1⟩:=lenRun false xs.length (false::(xs++tail)) [] [] [] r
  simp only [List.append_nil] at h1
  have h2:=ticks_one (lenEnd false (xs++tail) (List.replicate xs.length true) [] [] r1)
  obtain ⟨r3,h3⟩:=bitRun false xs tail [] [] (some false)
  simp only [List.append_nil] at h3
  have h4:=ticks_one (nextEnd false tail xs.reverse [] r3)
  obtain ⟨r5,h5⟩:=drainRun xs.reverse tail [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h5
  have h6:=ticks_one (drainEnd tail xs r5)
  have h7:=ticks_one (haltStep tail [] xs)
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7
  rw [show 4*xs.length+4=xs.length+1+2*xs.length+1+xs.length+1+1 by omega]
  simpa [wire,List.append_assoc] using ht

end SharpSparseBases.Algorithm.Binary.FieldParse
