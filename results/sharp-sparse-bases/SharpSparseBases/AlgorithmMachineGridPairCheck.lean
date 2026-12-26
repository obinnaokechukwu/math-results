module
public import SharpSparseBases.AlgorithmMachineUnaryEqual
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPairCheck
open Turing CountedStackCompiler StackLinker ConditionalTM2
inductive Bank | slot (b:Bool) | value (b:Bool) | scratch (b:Bool)
deriving DecidableEq,Fintype,Repr
inductive Phase | cmp (value:Bool) (q:UnaryEqual.Phase) | done (ok:Bool)
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def slot (v:Bool):UnaryEqual.Bank→Bank
  | .x=>if v then .value false else .slot false
  | .y=>if v then .value true else .slot true
  | .sx=>.scratch false
  | .sy=>.scratch true
def layout (v:Bool):Layout UnaryEqual.Alphabet Alphabet:=
  ⟨⟨slot v,by intro i j h;cases v <;> cases i <;> cases j <;> simp_all [slot]⟩,fun _=>Equiv.refl Bool⟩
def finish (v:Bool) (r:Reg):Phase:=
  if v then .done (r.getD false) else if r.getD false then .cmp true .left else .done true
def machine:Phase→Stmt
  | .cmp v q=>relocate (layout v) (.cmp v) (finish v) (UnaryEqual.machine q)
  | .done ok=>.load (fun _=>some ok) .halt
abbrev tok:=RowLookup.tokens
def owners (i j x y:ℕ):Bank→List Bool
  | .slot false=>tok i | .slot true=>tok j
  | .value false=>tok x | .value true=>tok y
  | .scratch _=>[]
def cfg (q:Option Phase) (r:Reg) (i j x y:ℕ):Cfg:=⟨q,r,owners i j x y⟩

theorem cmp_run (v:Bool) (i j x y:ℕ) (r:Reg):
    ∃ t≤2*((if v then x else i)+(if v then y else j))+5,
      Ticks (TM2.step machine) t
        (cfg (some (.cmp v .left)) r i j x y)
        (cfg (some (finish v (some (decide ((if v then x else i)=(if v then y else j))))))
          (some (decide ((if v then x else i)=(if v then y else j)))) i j x y) := by
  let X:=if v then x else i
  let Y:=if v then y else j
  obtain ⟨t,ht,hc⟩:=UnaryEqual.encoded X Y r
  have hb:Related (layout v) (.cmp v) (finish v)
      (UnaryEqual.cfg .left r (tok X) (tok Y) [] []) (cfg (some (.cmp v .left)) r i j x y):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases v <;> cases k <;> simp [project,layout,slot,cfg,owners,UnaryEqual.cfg,UnaryEqual.owners,X,Y]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (layout v) (.cmp v) (finish v) UnaryEqual.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (finish v (some (decide (X=Y))))) (some (decide (X=Y))) i j x y:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (finish v (some (decide (X=Y)))) at hq
    change r=some (decide (X=Y)) at hr
    subst q;subst r
    congr 1;funext k
    have hs (c:UnaryEqual.Bank):st (slot v c)=UnaryEqual.owners (tok X) (tok Y) [] [] c:=by
      have hh:=congrFun hproj c
      change (st (slot v c)).map id=_ at hh
      simpa using hh
    cases v <;> cases k with
    | scratch b=>cases b <;> first | exact hs .sx | exact hs .sy
    | slot b=>
      cases b <;> first | exact hs .x | exact hs .y | exact hf _ (by intro c;cases c <;> simp [layout,slot])
    | value b=>
      cases b <;> first | exact hs .x | exact hs .y | exact hf _ (by intro c;cases c <;> simp [layout,slot])
  exact ⟨t,ht,he ▸ hz⟩

theorem encoded (i j x y:ℕ) (r:Reg):
    ∃ t≤2*(i+j+x+y)+11,Ticks (TM2.step machine) t
      (cfg (some (.cmp false .left)) r i j x y)
      (cfg none (some (decide (i=j→x=y))) i j x y) := by
  obtain ⟨t,ht,h₁⟩:=cmp_run false i j x y r
  by_cases he:i=j
  · subst i
    simp [finish] at h₁ ht
    obtain ⟨u,hu,h₂⟩:=cmp_run true j j x y (some true)
    simp [finish] at h₂ hu
    have hh:TM2.step machine (cfg (some (.done (decide (x=y)))) (some (decide (x=y))) j j x y)=
      some (cfg none (some (decide (x=y))) j j x y):=rfl
    exact ⟨t+u+1,by omega,by simpa using ticks_join (ticks_join h₁ h₂) (ticks_one hh)⟩
  · simp [finish,he] at h₁ ht
    have hh:TM2.step machine (cfg (some (.done true)) (some false) i j x y)=
      some (cfg none (some true) i j x y):=rfl
    exact ⟨t+1,by omega,by simpa [he] using ticks_join h₁ (ticks_one hh)⟩

end SharpSparseBases.Algorithm.Binary.GridPairCheck
