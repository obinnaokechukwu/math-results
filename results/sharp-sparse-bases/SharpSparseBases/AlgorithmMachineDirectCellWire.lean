module
public import SharpSparseBases.AlgorithmMachineRecountSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectCellWire
open Turing CountedStackCompiler ConditionalTM2
inductive Part | y | rows | x deriving DecidableEq,Repr,Fintype
inductive Bank | field (j:Part) | saved | out deriving DecidableEq,Repr,Fintype
inductive Phase | endCell | closeLast | scan (j:Part) | restore (j:Part) | openLast | closeRow | openRow | mark | done
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def next : Part→Phase | .y=>.scan .rows | .rows=>.openLast | .x=>.openRow
def push (b:Bool) (p:Phase):Stmt:=.push .out (fun _=>b) (go p)
def machine:Phase→Stmt
 | .endCell=>push false .closeLast
 | .closeLast=>push true (.scan .y)
 | .scan j=>.pop (.field j) (fun _ b=>b) (.branch Option.isSome
    (.push .saved (fun b=>b.getD false) (push false (.scan j))) (go (.restore j)))
 | .restore j=>.pop .saved (fun _ b=>b) (.branch Option.isSome
    (.push (.field j) (fun b=>b.getD false) (go (.restore j))) (go (next j)))
 | .openLast=>push true .closeRow
 | .closeRow=>push true (.scan .x)
 | .openRow=>push true .mark
 | .mark=>push true .done
 | .done=>.load (fun _=>none) .halt
def owners (fields:Part→List Bool) (saved out:List Bool):Bank→List Bool
 | .field i=>fields i | .saved=>saved | .out=>out
def cfg (p:Option Phase) (v:Register) (fields:Part→List Bool) (saved out:List Bool):Cfg:=⟨p,v,owners fields saved out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> simp [machine,push,go,stackCalls]
set_option linter.unusedSimpArgs false in
theorem scanRun (j:Part) (fields:Part→List Bool) (xs saved out:List Bool) (v:Register):
 Ticks (TM2.step machine) (xs.length+1)
 (cfg (some (.scan j)) v (Function.update fields j xs) saved out)
 (cfg (some (.restore j)) none (Function.update fields j []) (xs.reverse++saved) (List.replicate xs.length false++out)):=by
 induction xs generalizing saved out v with
 | nil=>
   apply ticks_one
   simp [machine,go,TM2.step,TM2.stepAux,cfg,owners,Function.update]
 | cons x xs ih=>
   have h:TM2.step machine (cfg (some (.scan j)) v (Function.update fields j (x::xs)) saved out)=
    some (cfg (some (.scan j)) (some x) (Function.update fields j xs) (x::saved) (false::out)):=by
     simp [machine,go,push,TM2.step,TM2.stepAux,cfg,owners,Function.update]
     funext k;cases k with
     | field i=>by_cases hi:i=j <;> simp [owners,hi,Function.update]
     | _=>rfl
   have hh:=ticks_join (ticks_one h) (ih (x::saved) (false::out) (some x))
   have he:List.replicate xs.length false++false::out=List.replicate (xs.length+1) false++out:=by rw [List.replicate_succ',List.append_assoc];rfl
   rw [he] at hh
   simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
set_option linter.unusedSimpArgs false in
theorem restoreRun (j:Part) (fields:Part→List Bool) (xs saved out:List Bool) (v:Register):
 Ticks (TM2.step machine) (saved.length+1)
 (cfg (some (.restore j)) v (Function.update fields j xs) saved out)
 (cfg (some (next j)) none (Function.update fields j (saved.reverse++xs)) [] out):=by
 induction saved generalizing xs v with
 | nil=>apply ticks_one;simp [machine,go,TM2.step,TM2.stepAux,cfg,owners,Function.update]
 | cons x saved ih=>
   have h:TM2.step machine (cfg (some (.restore j)) v (Function.update fields j xs) (x::saved) out)=
    some (cfg (some (.restore j)) (some x) (Function.update fields j (x::xs)) saved out):=by
     simp [machine,go,TM2.step,TM2.stepAux,cfg,owners,Function.update]
     funext k;cases k with
     | field i=>by_cases hi:i=j <;> simp [owners,hi,Function.update]
     | _=>rfl
   simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ticks_join (ticks_one h) (ih (x::xs) (some x))
theorem fieldRun (j:Part) (fields:Part→List Bool) (out:List Bool) (v:Register):
 Ticks (TM2.step machine) (2*(fields j).length+2)
 (cfg (some (.scan j)) v fields [] out)
 (cfg (some (next j)) none fields [] (List.replicate (fields j).length false++out)):=by
 have h1:=scanRun j fields (fields j) [] out v
 have h2:=restoreRun j fields [] (fields j).reverse (List.replicate (fields j).length false++out) none
 have he:Function.update fields j (fields j)=fields:=by funext i;by_cases hi:i=j <;> simp [Function.update,hi]
 simp only [he,List.append_nil,List.reverse_reverse,List.length_reverse] at h1 h2
 have h:=ticks_join h1 h2
 convert h using 1;omega
def word (x R y:ℕ):List Bool:=true::Recount.cellWire [x,R+y]
set_option linter.unusedSimpArgs false in
theorem encoded (fields:Part→List Bool) (out:List Bool) (v:Register):
 Ticks (TM2.step machine) (2*((fields .x).length+(fields .rows).length+(fields .y).length)+13)
  (cfg (some .endCell) v fields [] out)
  (cfg none none fields [] (word (fields .x).length (fields .rows).length (fields .y).length++out)):=by
 let x:=(fields .x).length
 let R:=(fields .rows).length
 let y:=(fields .y).length
 have h1:TM2.step machine (cfg (some .endCell) v fields [] out)=some (cfg (some .closeLast) v fields [] (false::out)):=by simp [TM2.step,TM2.stepAux,machine,push,go,cfg,owners,Function.update];funext j;cases j <;> rfl
 have h2:TM2.step machine (cfg (some .closeLast) v fields [] (false::out))=some (cfg (some (.scan .y)) v fields [] (true::false::out)):=by simp [TM2.step,TM2.stepAux,machine,push,go,cfg,owners,Function.update];funext j;cases j <;> rfl
 have h3:=fieldRun .y fields (true::false::out) v
 have h4:=fieldRun .rows fields (List.replicate y false++true::false::out) none
 let tail:=List.replicate (R+y) false++true::false::out
 have htail:List.replicate R false++(List.replicate y false++true::false::out)=tail:=by unfold tail;rw [←List.append_assoc,←List.replicate_add]
 change Ticks (TM2.step machine) (2*R+2) (cfg (some (.scan .rows)) none fields [] (List.replicate y false++true::false::out))
   (cfg (some .openLast) none fields [] (List.replicate R false++(List.replicate y false++true::false::out))) at h4
 rw [htail] at h4
 have h5:TM2.step machine (cfg (some .openLast) none fields [] tail)=some (cfg (some .closeRow) none fields [] (true::tail)):=by simp [TM2.step,TM2.stepAux,machine,push,go,cfg,owners,Function.update];funext j;cases j <;> rfl
 have h6:TM2.step machine (cfg (some .closeRow) none fields [] (true::tail))=some (cfg (some (.scan .x)) none fields [] (true::true::tail)):=by simp [TM2.step,TM2.stepAux,machine,push,go,cfg,owners,Function.update];funext j;cases j <;> rfl
 have h7:=fieldRun .x fields (true::true::tail) none
 let row:=List.replicate x false++true::true::tail
 have h8:TM2.step machine (cfg (some .openRow) none fields [] row)=some (cfg (some .mark) none fields [] (true::row)):=by simp [TM2.step,TM2.stepAux,machine,push,go,cfg,owners,Function.update];funext j;cases j <;> rfl
 have h9:TM2.step machine (cfg (some .mark) none fields [] (true::row))=some (cfg (some .done) none fields [] (true::true::row)):=by simp [TM2.step,TM2.stepAux,machine,push,go,cfg,owners,Function.update];funext j;cases j <;> rfl
 have h10:TM2.step machine (cfg (some .done) none fields [] (true::true::row))=some (cfg none none fields [] (true::true::row)):=rfl
 have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h1) (ticks_one h2)) h3) h4) (ticks_one h5)) (ticks_one h6)) h7) (ticks_one h8)) (ticks_one h9)) (ticks_one h10)
 have he:true::true::row=word x R y++out:=by simp [word,Recount.cellWire,Recount.addrWire,row,tail,List.append_assoc]
 rw [he] at h
 change Ticks _ (2*(x+R+y)+13) _ _
 change Ticks _ (1+1+(2*y+2)+(2*R+2)+1+1+(2*x+2)+1+1+1) _ _ at h
 convert h using 1;omega
end SharpSparseBases.Algorithm.Binary.DirectCellWire
