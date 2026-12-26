module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
public import SharpSparseBases.AlgorithmMachineLookup

/-! Compare two actual unary-rank owners for equality, physically
restoring both operands (including a longer suffix) and returning a
literal Boolean in the finite register. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryEqual
open Turing ConditionalTM2 CountedStackCompiler
inductive Bank | x | y | sx | sy deriving DecidableEq, Repr, Fintype
inductive Phase | left | right | check | restoreX (ok : Bool) | restoreY (ok : Bool) | done (ok : Bool)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def pop (k : Bank) (p : Stmt):Stmt:=.pop k (fun _ x=>x) p
def put (k : Bank) (p : Stmt):Stmt:=.push k (fun r=>r.getD false) p
def go (p : Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
 | .left=>pop .x (.branch Option.isSome (put .sx (go .right)) (go .check))
 | .right=>pop .y (.branch Option.isSome (put .sy (go .left)) (go (.restoreX false)))
 | .check=>.peek .y (fun _ x=>x) (.goto fun r=>.restoreX (!r.isSome))
 | .restoreX ok=>pop .sx (.branch Option.isSome (put .x (go (.restoreX ok))) (go (.restoreY ok)))
 | .restoreY ok=>pop .sy (.branch Option.isSome (put .y (go (.restoreY ok))) (go (.done ok)))
 | .done ok=>.load (fun _=>some ok) .halt
def owners (x y sx sy : List Bool):Bank→List Bool
 | .x=>x | .y=>y | .sx=>sx | .sy=>sy
def cfg (p : Phase) (r : Reg) (x y sx sy : List Bool):Cfg:=⟨some p,r,owners x y sx sy⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤2:=by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
theorem both_step (x y : Bool) (xs ys sx sy : List Bool) (r : Reg):
    Ticks (TM2.step machine) 2 (cfg .left r (x::xs) (y::ys) sx sy)
      (cfg .left (some y) xs ys (x::sx) (y::sy)) := by
  refine .cons (b:=cfg .right (some x) xs (y::ys) (x::sx) sy) ?_ (.cons ?_ (.nil _))
  all_goals
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem restoreX_step (x : Bool) (ok : Bool) (xs ys sx sy : List Bool) (r : Reg):
    TM2.step machine (cfg (.restoreX ok) r xs ys (x::sx) sy)=
      some (cfg (.restoreX ok) (some x) (x::xs) ys sx sy) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
theorem restoreX_run (ok : Bool) (xs ys sx sy : List Bool) (r : Reg):
    ∃ z,Ticks (TM2.step machine) sx.length (cfg (.restoreX ok) r xs ys sx sy)
      (cfg (.restoreX ok) z (sx.reverse++xs) ys [] sy) := by
  induction sx generalizing xs r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x sx ih=>
    obtain ⟨z,h⟩:=ih (x::xs) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreX_step x ok xs ys sx sy r) h⟩
set_option linter.unusedSimpArgs false in
theorem restoreY_step (y : Bool) (ok : Bool) (xs ys sy : List Bool) (r : Reg):
    TM2.step machine (cfg (.restoreY ok) r xs ys [] (y::sy))=
      some (cfg (.restoreY ok) (some y) xs (y::ys) [] sy) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
theorem restoreY_run (ok : Bool) (xs ys sy : List Bool) (r : Reg):
    ∃ z,Ticks (TM2.step machine) sy.length (cfg (.restoreY ok) r xs ys [] sy)
      (cfg (.restoreY ok) z xs (sy.reverse++ys) [] []) := by
  induction sy generalizing ys r with
  | nil=>exact ⟨r,.nil _⟩
  | cons y sy ih=>
    obtain ⟨z,h⟩:=ih (y::ys) (some y)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreY_step y ok xs ys sy r) h⟩
set_option linter.unusedSimpArgs false in
theorem restore_both (ok : Bool) (xs ys sx sy : List Bool) (r : Reg):
    Ticks (TM2.step machine) (sx.length+sy.length+3) (cfg (.restoreX ok) r xs ys sx sy)
      ⟨none,some ok,owners (sx.reverse++xs) (sy.reverse++ys) [] []⟩ := by
  obtain ⟨r1,h1⟩:=restoreX_run ok xs ys sx sy r
  have h2 : TM2.step machine (cfg (.restoreX ok) r1 (sx.reverse++xs) ys [] sy)=
      some (cfg (.restoreY ok) none (sx.reverse++xs) ys [] sy) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
  obtain ⟨r2,h3⟩:=restoreY_run ok (sx.reverse++xs) ys sy none
  have h4 : TM2.step machine (cfg (.restoreY ok) r2 (sx.reverse++xs) (sy.reverse++ys) [] [])=
      some (cfg (.done ok) none (sx.reverse++xs) (sy.reverse++ys) [] []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
  have h5 : TM2.step machine (cfg (.done ok) none (sx.reverse++xs) (sy.reverse++ys) [] [])=
      some ⟨none,some ok,owners (sx.reverse++xs) (sy.reverse++ys) [] []⟩:=rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join h1 (ticks_one h2)) h3) (ticks_one h4)) (ticks_one h5)
  convert h using 1;omega

set_option linter.unusedSimpArgs false in
theorem run (xs ys sx sy : List Bool) (r : Reg):
    ∃ n≤2*(xs.length+ys.length)+sx.length+sy.length+5,
      Ticks (TM2.step machine) n (cfg .left r xs ys sx sy)
        ⟨none,some (decide (xs.length=ys.length)),owners (sx.reverse++xs) (sy.reverse++ys) [] []⟩ := by
  induction xs generalizing ys sx sy r with
  | nil=>
    have h1 : TM2.step machine (cfg .left r [] ys sx sy)=some (cfg .check none [] ys sx sy):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
    have h2 : TM2.step machine (cfg .check none [] ys sx sy)=
        some (cfg (.restoreX (decide (([]:List Bool).length=ys.length))) ys.head? [] ys sx sy) := by
      cases ys <;> rfl
    have h3:=restore_both (decide (([]:List Bool).length=ys.length)) [] ys sx sy ys.head?
    exact ⟨2+(sx.length+sy.length+3),by simp;omega,ticks_join (ticks_join (ticks_one h1) (ticks_one h2)) h3⟩
  | cons x xs ih=>
    cases ys with
    | nil=>
      have h1 : TM2.step machine (cfg .left r (x::xs) [] sx sy)=
        some (cfg .right (some x) xs [] (x::sx) sy):=by
        simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
      have h2 : TM2.step machine (cfg .right (some x) xs [] (x::sx) sy)=
        some (cfg (.restoreX false) none xs [] (x::sx) sy):=by
        simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
      have h3:=restore_both false xs [] (x::sx) sy none
      refine ⟨2+((x::sx).length+sy.length+3),by simp;omega,?_⟩
      simpa [List.reverse_cons,List.append_assoc] using ticks_join (ticks_join (ticks_one h1) (ticks_one h2)) h3
    | cons y ys=>
      obtain ⟨n,hn,h⟩:=ih ys (x::sx) (y::sy) (some y)
      refine ⟨2+n,by simp at *;omega,?_⟩
      simpa [List.reverse_cons,List.append_assoc] using ticks_join (both_step x y xs ys sx sy r) h

theorem encoded (x y : ℕ) (r : Reg):
    ∃ n≤2*(x+y)+5,Ticks (TM2.step machine) n (cfg .left r (RowLookup.tokens x) (RowLookup.tokens y) [] [])
      ⟨none,some (decide (x=y)),owners (RowLookup.tokens x) (RowLookup.tokens y) [] []⟩ := by
  simpa [RowLookup.tokens] using run (RowLookup.tokens x) (RowLookup.tokens y) [] [] r
end SharpSparseBases.Algorithm.Binary.UnaryEqual
