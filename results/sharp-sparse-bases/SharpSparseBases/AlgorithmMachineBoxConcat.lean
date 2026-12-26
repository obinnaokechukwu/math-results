module
public import SharpSparseBases.AlgorithmMachineReverseMove

/-! Actual concatenate the three disjoint Boolean row/middle/last masks
into one canonical trial label bitmap. Each input word is physically
moved through reverse storage, from last to first; no bulk list append. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BoxConcat
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | part (i:Fin 3) | temp | out deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | take (i:Fin 3) (p:ReverseMove.Phase) | restore (i:Fin 3) (p:ReverseMove.Phase) | done
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def takeSlot (i:Fin 3):ReverseMove.Bank→Bank
  | .word=>.part i | .out=>.temp
def takeLayout (i:Fin 3):Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨takeSlot i,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def restoreSlot:ReverseMove.Bank→Bank
  | .word=>.temp | .out=>.out
def restoreLayout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨restoreSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def next (i:Fin 3) (_:Register):Phase:=
  if h:i.val=0 then .done else .take ⟨i.val-1,by omega⟩ .move
def machine:Phase→Stmt
  | .take i p=>relocate (takeLayout i) (Phase.take i) (fun _=>.restore i .move) (ReverseMove.machine p)
  | .restore i p=>relocate restoreLayout (Phase.restore i) (next i) (ReverseMove.machine p)
  | .done=>.halt
def owners (parts:Fin 3→List Bool) (temp out:List Bool):∀ k:Bank,List (Alphabet k)
  | .part i=>parts i | .temp=>temp | .out=>out
def cfg (p:Option Phase) (r:Register) (parts:Fin 3→List Bool) (temp out:List Bool):Cfg:=
  ⟨p,r,owners parts temp out⟩
def input (row mid last:List Bool) (r:Register):Cfg:=cfg (some (.take 2 .move)) r ![row,mid,last] [] []
def output (row mid last:List Bool):Cfg:=cfg none none (fun _=>[]) [] (row++mid++last)
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | take i p=>rw [machine,relocate_calls];exact ReverseMove.stack_calls p
  | restore i p=>rw [machine,relocate_calls];exact ReverseMove.stack_calls p
  | done=>decide
theorem take_stage (i:Fin 3) (parts:Fin 3→List Bool) (out:List Bool) (r:Register):
    Ticks (TM2.step machine) ((parts i).length+2)
      (cfg (some (.take i .move)) r parts [] out)
      (cfg (some (.restore i .move)) none (Function.update parts i []) (parts i).reverse out) := by
  have hr:Related (takeLayout i) (Phase.take i) (fun _=>.restore i .move)
      (ReverseMove.cfg (some .move) r (parts i) []) (cfg (some (.take i .move)) r parts [] out) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_
    simp only [List.map_id_fun,id_eq];cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (takeLayout i) (Phase.take i) (fun _=>.restore i .move)
    ReverseMove.machine machine (fun _=>rfl) (ReverseMove.encoded (parts i) [] r) hr
  have he:u=owners (Function.update parts i []) (parts i).reverse out:=by
    funext k
    cases k with
    | part j=>
      by_cases h:j=i
      · subst j
        have h:=congrFun hp ReverseMove.Bank.word
        change (u (.part i)).map id=[] at h
        simpa only [List.map_id_fun,id_eq,owners,Function.update_self] using h
      · rw [hf _ (by intro j e;cases j with | word=>exact h (Bank.part.inj e) | out=>cases e)]
        change parts j=Function.update parts i [] j
        rw [Function.update_of_ne h]
    | temp=>
      have h:=congrFun hp ReverseMove.Bank.out
      change (u .temp).map id=(parts i).reverse++[] at h
      simpa only [List.map_id_fun,id_eq,List.append_nil,owners] using h
    | out=>exact hf _ (by intro j e;cases j <;> cases e)
  rw [he] at hu
  exact hu
theorem restore_stage (i:Fin 3) (parts:Fin 3→List Bool) (tmp out:List Bool):
    Ticks (TM2.step machine) (tmp.length+2)
      (cfg (some (.restore i .move)) none parts tmp out)
      (cfg (some (next i none)) none parts [] (tmp.reverse++out)) := by
  have hr:Related restoreLayout (Phase.restore i) (next i)
      (ReverseMove.cfg (some .move) none tmp out) (cfg (some (.restore i .move)) none parts tmp out):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_
    simp only [List.map_id_fun,id_eq];cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next restoreLayout (Phase.restore i) (next i)
    ReverseMove.machine machine (fun _=>rfl) (ReverseMove.encoded tmp out none) hr
  have he:u=owners parts [] (tmp.reverse++out):=by
    funext k
    cases k with
    | temp=>
      have h:=congrFun hp ReverseMove.Bank.word
      change (u .temp).map id=[] at h
      simpa only [List.map_id_fun,id_eq,owners] using h
    | out=>
      have h:=congrFun hp ReverseMove.Bank.out
      change (u .out).map id=tmp.reverse++out at h
      simpa only [List.map_id_fun,id_eq,owners] using h
    | part i=>exact hf _ (by intro j e;cases j <;> cases e)
  rw [he] at hu
  exact hu
theorem stage (i:Fin 3) (parts:Fin 3→List Bool) (out:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*(parts i).length+4)
      (cfg (some (.take i .move)) r parts [] out)
      (cfg (some (next i none)) none (Function.update parts i []) [] (parts i++out)) := by
  have h₁:=take_stage i parts out r
  have h₂:=restore_stage i (Function.update parts i []) (parts i).reverse out
  simp only [List.reverse_reverse,List.length_reverse] at h₂
  have h:=ticks_join h₁ h₂
  convert h using 1;omega
theorem encoded (row mid last:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*(row.length+mid.length+last.length)+13)
      (input row mid last r) (output row mid last) := by
  have h₁:=stage 2 ![row,mid,last] [] r
  have e₁:Function.update (![row,mid,last]:Fin 3→List Bool) 2 []=(![row,mid,[]]:Fin 3→List Bool):=by
    funext i;fin_cases i <;> rfl
  rw [e₁] at h₁
  have h₂:=stage 1 ![row,mid,[]] last none
  have e₂:Function.update (![row,mid,[]]:Fin 3→List Bool) 1 []=(![row,[],[]]:Fin 3→List Bool):=by
    funext i;fin_cases i <;> rfl
  rw [e₂] at h₂
  have h₃:=stage 0 ![row,[],[]] (mid++last) none
  have e₃:Function.update (![row,[],[]]:Fin 3→List Bool) 0 []=(fun _=>[] : Fin 3→List Bool):=by
    funext i;fin_cases i <;> rfl
  rw [e₃] at h₃
  change Ticks (TM2.step machine) (2*last.length+4) (input row mid last r) (cfg (some (.take 1 .move)) none ![row,mid,[]] [] (last++[])) at h₁
  simp only [List.append_nil] at h₁
  change Ticks (TM2.step machine) (2*mid.length+4) (cfg (some (.take 1 .move)) none ![row,mid,[]] [] last)
    (cfg (some (.take 0 .move)) none ![row,[],[]] [] (mid++last)) at h₂
  change Ticks (TM2.step machine) (2*row.length+4) (cfg (some (.take 0 .move)) none ![row,[],[]] [] (mid++last))
    (cfg (some .done) none (fun _=>[]) [] (row++(mid++last))) at h₃
  rw [←List.append_assoc] at h₃
  have h₄:TM2.step machine (cfg (some .done) none (fun _=>[]) [] (row++mid++last))=some (output row mid last):=rfl
  have h:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)
  convert h using 1;omega
end SharpSparseBases.Algorithm.Binary.BoxConcat
