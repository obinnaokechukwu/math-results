module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic

/-! Actual penalty condition: compare disposable physical unary rank
copies i,j, then scan two actual cell mark words for overlap. Every
input token is consumed; no precomputed comparison or overlap flag. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PenaltyFlag
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | i | j | a | d deriving DecidableEq,Repr,Fintype
inductive Phase | i | j | endI | drainI | drainJ (lt:Bool) | a (lt hit:Bool)
  | d (lt hit bit:Bool) | done (flag:Bool) | error
deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def machine:Phase→Stmt
  | .i=>.pop .i (fun _ x=>x) (.goto fun | some _=>.j | none=>.endI)
  | .j=>.pop .j (fun _ x=>x) (.goto fun | some _=>.i | none=>.drainI)
  | .endI=>.pop .j (fun _ x=>x) (.goto fun x=>.drainJ x.isSome)
  | .drainI=>.pop .i (fun _ x=>x) (.goto fun | some _=>.drainI | none=>.a false false)
  | .drainJ lt=>.pop .j (fun _ x=>x) (.goto fun | some _=>.drainJ lt | none=>.a lt false)
  | .a lt hit=>.pop .a (fun _ x=>x) (.goto fun | some x=>.d lt hit x | none=>.done (lt&&hit))
  | .d lt hit x=>.pop .d (fun _ x=>x) (.goto fun | some y=>.a lt (hit||(x&&y)) | none=>.error)
  | .done f=>.load (fun _=>some f) .halt
  | .error=>.halt
def owners (i j a d:List Bool):Bank→List Bool
  | .i=>i | .j=>j | .a=>a | .d=>d
def cfg (p:Option Phase) (r:Register) (i j a d:List Bool):Cfg:=⟨p,r,owners i j a d⟩
def overlap (a d:List Bool):Bool:=(List.zipWith (·&&·) a d).any id
def input (i j:ℕ) (a d:List Bool):Cfg:=cfg (some .i) none (List.replicate i false) (List.replicate j false) a d
def output (f:Bool):Cfg:=cfg none (some f) [] [] [] []
theorem stack_calls (p:Phase):stackCalls (machine p)≤1:=by cases p <;> decide +revert
set_option linter.unusedSimpArgs false in
theorem drainI (is a d:List Bool) (r:Register):
    Ticks (TM2.step machine) (is.length+1) (cfg (some .drainI) r is [] a d)
      (cfg (some (.a false false)) none [] [] a d) :=by
  induction is generalizing r with
  | nil=>
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,cfg,owners]
  | cons x xs ih=>
    have h:TM2.step machine (cfg (some .drainI) r (x::xs) [] a d)=some (cfg (some .drainI) (some x) xs [] a d):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
      funext k;cases k <;> rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (some x))
set_option linter.unusedSimpArgs false in
theorem drainJ (js a d:List Bool) (lt:Bool) (r:Register):
    Ticks (TM2.step machine) (js.length+1) (cfg (some (.drainJ lt)) r [] js a d)
      (cfg (some (.a lt false)) none [] [] a d) :=by
  induction js generalizing r with
  | nil=>
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,cfg,owners]
  | cons x xs ih=>
    have h:TM2.step machine (cfg (some (.drainJ lt)) r [] (x::xs) a d)=some (cfg (some (.drainJ lt)) (some x) [] xs a d):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
      funext k;cases k <;> rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (some x))
set_option linter.unusedSimpArgs false in
theorem compare_run (is js a d:List Bool) (r:Register):
    ∃ n ≤ is.length+js.length+3,Ticks (TM2.step machine) n
      (cfg (some .i) r is js a d) (cfg (some (.a (decide (is.length<js.length)) false)) none [] [] a d) :=by
  induction is generalizing js r with
  | nil=>
    have h₁:TM2.step machine (cfg (some .i) r [] js a d)=some (cfg (some .endI) none [] js a d):=by simp [machine,TM2.step,TM2.stepAux,cfg,owners]
    cases js with
    | nil=>
      have h₂:TM2.step machine (cfg (some .endI) none [] [] a d)=some (cfg (some (.drainJ false)) none [] [] a d):=by simp [machine,TM2.step,TM2.stepAux,cfg,owners]
      exact ⟨3,by simp,ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) (drainJ [] a d false none)⟩
    | cons y ys=>
      have h₂:TM2.step machine (cfg (some .endI) none [] (y::ys) a d)=some (cfg (some (.drainJ true)) (some y) [] ys a d):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
        funext k;cases k <;> rfl
      refine ⟨1+1+(ys.length+1),by simp;omega,?_⟩
      exact ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) (drainJ ys a d true (some y))
  | cons x xs ih=>
    have h₁:TM2.step machine (cfg (some .i) r (x::xs) js a d)=some (cfg (some .j) (some x) xs js a d):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
      funext k;cases k <;> rfl
    cases js with
    | nil=>
      have h₂:TM2.step machine (cfg (some .j) (some x) xs [] a d)=some (cfg (some .drainI) none xs [] a d):=by simp [machine,TM2.step,TM2.stepAux,cfg,owners]
      refine ⟨1+1+(xs.length+1),by simp;omega,?_⟩
      exact ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) (drainI xs a d none)
    | cons y ys=>
      have h₂:TM2.step machine (cfg (some .j) (some x) xs (y::ys) a d)=some (cfg (some .i) (some y) xs ys a d):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
        funext k;cases k <;> rfl
      obtain ⟨n,hn,h⟩:=ih ys (some y)
      refine ⟨1+1+n,by simp;omega,?_⟩
      simpa using ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) h
set_option linter.unusedSimpArgs false in
theorem overlap_run (a d:List Bool) (h:a.length=d.length) (lt hit:Bool) (r:Register):
    Ticks (TM2.step machine) (2*a.length+2) (cfg (some (.a lt hit)) r [] [] a d)
      (output (lt&&(hit||overlap a d))) :=by
  induction a generalizing d r hit with
  | nil=>
    cases d with
    | nil=>
      have h₁:TM2.step machine (cfg (some (.a lt hit)) r [] [] [] [])=some (cfg (some (.done (lt&&hit))) none [] [] [] []):=by simp [machine,TM2.step,TM2.stepAux,cfg,owners]
      exact Ticks.cons h₁ (ticks_one (by simp [output,overlap,machine,TM2.step,TM2.stepAux,cfg]))
    | cons=>simp at h
  | cons x xs ih=>
    cases d with
    | nil=>simp at h
    | cons y ys=>
      have hlen:xs.length=ys.length:=by simpa using h
      have h₁:TM2.step machine (cfg (some (.a lt hit)) r [] [] (x::xs) (y::ys))=
        some (cfg (some (.d lt hit x)) (some x) [] [] xs (y::ys)):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
        funext k;cases k <;> rfl
      have h₂:TM2.step machine (cfg (some (.d lt hit x)) (some x) [] [] xs (y::ys))=
        some (cfg (some (.a lt (hit||(x&&y)))) (some y) [] [] xs ys):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
        funext k;cases k <;> rfl
      have ht:=ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) (ih ys hlen (hit||(x&&y)) (some y))
      simpa [overlap,Bool.or_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht
theorem encoded (i j:ℕ) (a d:List Bool) (h:a.length=d.length):
    ∃ n ≤ i+j+2*a.length+5,Ticks (TM2.step machine) n (input i j a d)
      (output (decide (i<j)&&overlap a d)) :=by
  obtain ⟨n,hn,h₁⟩:=compare_run (List.replicate i false) (List.replicate j false) a d none
  simp only [List.length_replicate] at hn h₁
  have h₂:=overlap_run a d h (decide (i<j)) false none
  simp only [Bool.false_or] at h₂
  exact ⟨n+(2*a.length+2),by omega,ticks_join h₁ h₂⟩
end SharpSparseBases.Algorithm.Binary.PenaltyFlag
