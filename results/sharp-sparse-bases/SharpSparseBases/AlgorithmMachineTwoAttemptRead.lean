module
public import SharpSparseBases.AlgorithmMachineTwoThresholdTriplesSource
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler

/-! Physical parser for one literal direct trial descriptor. Each
true unary payload is read, once per actual length marker, and is
converted to the false-token convention of the width/row controllers.
The exact untouched remaining descriptor stream is returned. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAttemptRead
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | stream | count | out (j:Fin 3) deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | head | len (j:Fin 3) | next (j:Fin 3) | bit (j:Fin 3) | done | error deriving DecidableEq,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def after (j:Fin 3):Phase:=if h:j.val+1<3 then .len ⟨j.val+1,h⟩ else .done
def machine:Phase→Stmt
  | .head=>.pop .stream (fun _ x=>x) (.goto fun | some true=>.len 0 | some false=>.done | _=>.error)
  | .len j=>.pop .stream (fun _ x=>x) (.branch (·=some true)
      (.push .count (fun _=>false) (go (.len j))) (.goto fun | some false=>.next j | _=>.error))
  | .next j=>.pop .count (fun _ x=>x) (.branch Option.isSome (go (.bit j)) (go (after j)))
  | .bit j=>.pop .stream (fun _ x=>x) (.branch (·=some true) (.push (.out j) (fun _=>false) (go (.next j))) (go .error))
  | .done | .error=>.halt
def owners (stream count:List Bool) (out:Fin 3→List Bool):Bank→List Bool
  | .stream=>stream | .count=>count | .out i=>out i
def cfg (p:Option Phase) (r:Register) (stream count:List Bool) (out:Fin 3→List Bool):Cfg:=⟨p,r,owners stream count out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p <;> simp [machine,stackCalls,go]
set_option linter.unusedSimpArgs false in
theorem len_run (j:Fin 3) (n c:ℕ) (tail:List Bool) (out:Fin 3→List Bool) (r:Register):
    Ticks (TM2.step machine) (n+1) (cfg (some (.len j)) r (List.replicate n true++false::tail) (List.replicate c false) out)
      (cfg (some (.next j)) (some false) tail (List.replicate (n+c) false) out):=by
  induction n generalizing c r with
  | zero=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update];funext j;cases j <;> rfl
  | succ n ih=>
    have h:TM2.step machine (cfg (some (.len j)) r (List.replicate (n+1) true++false::tail) (List.replicate c false) out)=
      some (cfg (some (.len j)) (some true) (List.replicate n true++false::tail) (List.replicate (c+1) false) out):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,List.replicate_succ]
      funext j;cases j <;> rfl
    have hh:=Ticks.cons h (ih (c+1) (some true))
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
set_option linter.unusedSimpArgs false in
theorem bit_run (j:Fin 3) (n:ℕ) (tail:List Bool) (out:Fin 3→List Bool) (r:Register):
    Ticks (TM2.step machine) (2*n+1)
      (cfg (some (.next j)) r (List.replicate n true++tail) (List.replicate n false) out)
      (cfg (some (after j)) none tail [] (Function.update out j (List.replicate n false++out j))):=by
  induction n generalizing out r with
  | zero=>
    apply ticks_one
    have e:Function.update out j (out j)=out:=by funext k;by_cases h:k=j <;> simp_all
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,e,Function.update]
  | succ n ih=>
    let out':=Function.update out j (false::out j)
    have h1:TM2.step machine (cfg (some (.next j)) r (List.replicate (n+1) true++tail) (List.replicate (n+1) false) out)=
      some (cfg (some (.bit j)) (some false) (List.replicate (n+1) true++tail) (List.replicate n false) out):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,List.replicate_succ];funext j;cases j <;> rfl
    have h2:TM2.step machine (cfg (some (.bit j)) (some false) (List.replicate (n+1) true++tail) (List.replicate n false) out)=
      some (cfg (some (.next j)) (some true) (List.replicate n true++tail) (List.replicate n false) out'):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,List.replicate_succ,out']
      funext k;cases k with
      | out k=>by_cases e:k=j <;> simp_all [owners,Function.update]
      | _=>rfl
    have hh:=ih out' (some true)
    have he:Function.update out' j (List.replicate n false++out' j)=
      Function.update out j (List.replicate (n+1) false++out j):=by
      funext k;by_cases e:k=j
      · subst k;simp [out',List.replicate_succ',List.append_assoc]
      · simp [out',e]
    rw [he] at hh
    have ht:=ticks_join (ticks_join (ticks_one h1) (ticks_one h2)) hh
    convert ht using 1;omega
theorem field_run (j:Fin 3) (n:ℕ) (tail:List Bool) (out:Fin 3→List Bool) (r:Register):
    Ticks (TM2.step machine) (3*n+2)
      (cfg (some (.len j)) r (FieldParse.wire (List.replicate n true)++tail) [] out)
      (cfg (some (after j)) none tail [] (Function.update out j (List.replicate n false++out j))):=by
  have h1:=len_run j n 0 (List.replicate n true++tail) out r
  have h2:=bit_run j n tail out (some false)
  simp only [Nat.add_zero,List.replicate_zero] at h1
  have ht:=ticks_join h1 h2
  simp only [FieldParse.wire,List.length_replicate,List.append_assoc,List.cons_append]
  convert ht using 1;omega
theorem encoded (B k t:ℕ) (tail:List Bool):
    Ticks (TM2.step machine) (3*(B+k+t)+8)
      (cfg (some .head) none (TwoThresholdTriples.record B k t++tail) [] (fun _=>[]))
      (cfg none none tail [] ![List.replicate B false,List.replicate k false,List.replicate t false]):=by
  let a:=FieldParse.wire (List.replicate B true)
  let b:=FieldParse.wire (List.replicate k true)
  let c:=FieldParse.wire (List.replicate t true)
  let o0:Fin 3→List Bool:=fun _=>[]
  let o1:=Function.update o0 0 (List.replicate B false)
  let o2:=Function.update o1 1 (List.replicate k false)
  let o3:=Function.update o2 2 (List.replicate t false)
  have h1:TM2.step machine (cfg (some .head) none (TwoThresholdTriples.record B k t++tail) [] o0)=
    some (cfg (some (.len 0)) (some true) (a++(b++(c++tail))) [] o0):=by
      simp only [TwoThresholdTriples.record,TwoThresholdTriples.tok,List.cons_append,List.append_assoc,a,b,c]
      simp [machine,TM2.step,TM2.stepAux,cfg,owners]
      funext j;cases j <;> rfl
  have h2:=field_run 0 B (b++(c++tail)) o0 (some true)
  have h3:=field_run 1 k (c++tail) o1 none
  have h4:=field_run 2 t tail o2 none
  have a0:after 0=.len 1:=by decide
  have a1:after 1=.len 2:=by decide
  have a2:after 2=.done:=by decide
  have h2':Function.update o0 0 (List.replicate B false++o0 0)=o1:=by simp [o0,o1]
  have h3':Function.update o1 1 (List.replicate k false++o1 1)=o2:=by simp [o1,o0,o2]
  have h4':Function.update o2 2 (List.replicate t false++o2 2)=o3:=by simp [o1,o0,o2,o3]
  rw [a0,h2'] at h2;rw [a1,h3'] at h3;rw [a2,h4'] at h4
  have h5:Ticks (TM2.step machine) 1 (cfg (some .done) none tail [] o3) (cfg none none tail [] o3):=ticks_one rfl
  have e:o3=![List.replicate B false,List.replicate k false,List.replicate t false]:=by funext i;fin_cases i <;> rfl
  rw [←e]
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h1) h2) h3) h4) h5
  convert ht using 1;omega
end SharpSparseBases.Algorithm.Binary.TwoAttemptRead
