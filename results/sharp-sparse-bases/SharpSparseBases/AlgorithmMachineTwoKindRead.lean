module
public import SharpSparseBases.AlgorithmMachineTwoPlanList

/-! Consume actual target and requested-output bitmap bits for one
column and emit the exact first/paired source kind wire. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoKindRead
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | targetX | anyX | targetY | anyY | out deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | start (pair : Bool) | any1 (pair target : Bool) | target2 (c : ColumnKind)
  | any2 (c : ColumnKind) (target : Bool) | emit (k : TwoPlanList.Kind) | done | error deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def kind (t a : Bool):ColumnKind:=if t then .target else if a then .other else .unused
def pushWord : List Bool→Stmt
  | []=>.goto fun _=>.done
  | x::xs=>.push .out (fun _=>x) (pushWord xs)
def machine : Phase→Stmt
  | .start pair=>.pop .targetX (fun _ x=>x) (.goto fun | some t=>.any1 pair t | none=>.error)
  | .any1 pair t=>.pop .anyX (fun _ x=>x) (.goto fun
      | some a=>if pair then .target2 (kind t a) else .emit (.first (kind t a))
      | none=>.error)
  | .target2 c=>.pop .targetY (fun _ x=>x) (.goto fun | some t=>.any2 c t | none=>.error)
  | .any2 c t=>.pop .anyY (fun _ x=>x) (.goto fun | some a=>.emit (.pair c (kind t a)) | none=>.error)
  | .emit k=>pushWord k.wire.reverse
  | .done | .error=>.halt
def owners (tx ax ty ay out : List Bool):Bank→List Bool
  | .targetX=>tx | .anyX=>ax | .targetY=>ty | .anyY=>ay | .out=>out
def cfg (p : Phase) (r : Reg) (tx ax ty ay out : List Bool):Cfg:=⟨some p,r,owners tx ax ty ay out⟩
theorem push_calls (xs : List Bool):stackCalls (pushWord xs)=xs.length:=by induction xs <;> simp_all [pushWord,stackCalls]
theorem stack_calls (p : Phase):stackCalls (machine p)≤5 := by
  cases p with
  | emit k=>rw [machine,push_calls,List.length_reverse];cases k <;> simp [TwoPlanList.Kind.wire]
  | _=>simp [machine,stackCalls]
private theorem push_step (word tx ax ty ay out : List Bool) (r : Reg):
    TM2.stepAux (pushWord word) r (owners tx ax ty ay out)=
      ⟨some .done,r,owners tx ax ty ay (word.reverse++out)⟩ := by
  induction word generalizing out with
  | nil=>rfl
  | cons x xs ih=>
    simp only [pushWord,TM2.stepAux]
    have he : Function.update (owners tx ax ty ay out) .out (x::out)=owners tx ax ty ay (x::out):=by
      funext j;cases j <;> rfl
    change TM2.stepAux (pushWord xs) r (Function.update (owners tx ax ty ay out) .out (x::out))=_
    rw [he,ih]
    simp [List.reverse_cons,List.append_assoc]
theorem emit_run (k : TwoPlanList.Kind) (tx ax ty ay : List Bool) (r : Reg):
    Ticks (TM2.step machine) 2 (cfg (.emit k) r tx ax ty ay [])
      ⟨none,r,owners tx ax ty ay k.wire⟩ := by
  have h : TM2.step machine (cfg (.emit k) r tx ax ty ay [])=
      some (cfg .done r tx ax ty ay k.wire) := by
    change some (TM2.stepAux (pushWord k.wire.reverse) r (owners tx ax ty ay []))=_
    rw [push_step];simp [cfg]
  exact .cons h (.cons rfl (.nil _))
set_option linter.unusedSimpArgs false in
theorem first_run (t a : Bool) (tx ax ty ay : List Bool) (r : Reg):
    Ticks (TM2.step machine) 4 (cfg (.start false) r (t::tx) (a::ax) ty ay [])
      ⟨none,some a,owners tx ax ty ay (TwoPlanList.Kind.first (kind t a)).wire⟩ := by
  have h1 : TM2.step machine (cfg (.start false) r (t::tx) (a::ax) ty ay [])=
      some (cfg (.any1 false t) (some t) tx (a::ax) ty ay []) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
  have h2 : TM2.step machine (cfg (.any1 false t) (some t) tx (a::ax) ty ay [])=
      some (cfg (.emit (.first (kind t a))) (some a) tx ax ty ay []) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
  exact .cons h1 (.cons h2 (emit_run (.first (kind t a)) tx ax ty ay (some a)))
set_option linter.unusedSimpArgs false in
theorem pair_run (t a u b : Bool) (tx ax ty ay : List Bool) (r : Reg):
    Ticks (TM2.step machine) 6 (cfg (.start true) r (t::tx) (a::ax) (u::ty) (b::ay) [])
      ⟨none,some b,owners tx ax ty ay (TwoPlanList.Kind.pair (kind t a) (kind u b)).wire⟩ := by
  have h1 : TM2.step machine (cfg (.start true) r (t::tx) (a::ax) (u::ty) (b::ay) [])=
      some (cfg (.any1 true t) (some t) tx (a::ax) (u::ty) (b::ay) []) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
  have h2 : TM2.step machine (cfg (.any1 true t) (some t) tx (a::ax) (u::ty) (b::ay) [])=
      some (cfg (.target2 (kind t a)) (some a) tx ax (u::ty) (b::ay) []) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
  have h3 : TM2.step machine (cfg (.target2 (kind t a)) (some a) tx ax (u::ty) (b::ay) [])=
      some (cfg (.any2 (kind t a) u) (some u) tx ax ty (b::ay) []) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
  have h4 : TM2.step machine (cfg (.any2 (kind t a) u) (some u) tx ax ty (b::ay) [])=
      some (cfg (.emit (.pair (kind t a) (kind u b))) (some b) tx ax ty ay []) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
  exact .cons h1 (.cons h2 (.cons h3 (.cons h4 (emit_run (.pair (kind t a) (kind u b)) tx ax ty ay (some b)))))
end SharpSparseBases.Algorithm.Binary.TwoKindRead
