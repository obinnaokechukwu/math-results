module
public import SharpSparseBases.AlgorithmMachineDenseRowRead
public import SharpSparseBases.AlgorithmMachineWeightedFactor

/-! Actual four row membership lookups for one unary source token.
The shared column rank is physically preserved through all one-bit
row reads. Finite control holds only the four Boolean answers and
emits the literal source hit/paired tag. The selected row masks are
retained; no per-token membership flags are supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TokenTag
open Turing ConditionalTM2 CountedStackCompiler StackLinker
abbrev tokens:=RowLookup.tokens
inductive Mode | hit (must allowed : Bool) | paired deriving DecidableEq, Repr, Fintype
def tag : Mode→(Fin 4→Bool)→WeightedTag.Tag
 | .hit must allowed,flags=>.hit must (allowed && flags 0)
 | .paired,flags=>.paired (flags 0) (flags 1) (flags 2) (flags 3)
inductive Bank | dense (k : DenseRowRead.Bank) | col | data (i : Fin 4) | flag | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase
 | read (m : Mode) (i : Fin 4) (flags : Fin 4→Bool) (p : DenseRowRead.Phase)
 | consume (m : Mode) (i : Fin 4) (flags : Fin 4→Bool)
 | reset (m : Mode) (i : Fin 4) (flags : Fin 4→Bool)
 | emit (m : Mode) (flags : Fin 4→Bool) | done | error
deriving DecidableEq, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def slot (i : Fin 4) : DenseRowRead.Bank→Bank
 | .row=>.col | .table=>.data i | .out=>.flag | k=>.dense k
def layout (i : Fin 4):Layout DenseRowRead.Alphabet Alphabet:=
 ⟨⟨slot i,by intro k l h;cases k <;> cases l <;> simp_all [slot]⟩,fun _=>Equiv.refl Bool⟩
def next (m : Mode) (i : Fin 4) (flags : Fin 4→Bool) : Phase:=
  if h:i.val+1<4 then .reset m ⟨i.val+1,h⟩ flags else .emit m flags
def pushBits : List Bool→Stmt→Stmt
 | [],p=>p
 | x::xs,p=>.push .out (fun _=>x) (pushBits xs p)
def machine : Phase→Stmt
 | .read m i flags p=>relocate (layout i) (Phase.read m i flags) (fun _=>.consume m i flags) (DenseRowRead.machine p)
 | .consume m i flags=>.pop .flag (fun _ x=>x) (.goto fun r=>r.elim .error (fun b=>next m i (Function.update flags i b)))
 | .reset m i flags=>.load (fun _=>none) (.goto fun _=>.read m i flags (.index .take))
 | .emit m flags=>pushBits (WeightedFactor.tagWire (tag m flags)) (.load (fun _=>none) (.goto fun _=>.done))
 | .done | .error=>.halt
def owners (col : List Bool) (rows : Fin 4→List Bool) (flag out : List Bool):Bank→List Bool
 | .dense k=>DenseRowRead.owners [] [false] [] [] [] [] [] k
 | .col=>col | .data i=>rows i | .flag=>flag | .out=>out
def cfg (p : Phase) (r : Reg) (c : ℕ) (rows : Fin 4→List Bool) (flag out : List Bool) : Cfg:=
 ⟨some p,r,owners (tokens c) rows flag out⟩

theorem push_calls (xs : List Bool) (p : Stmt) : stackCalls (pushBits xs p)=xs.length+stackCalls p := by
  induction xs with
  | nil=>simp [pushBits]
  | cons x xs ih=>simp [pushBits,stackCalls,ih];omega
theorem tag_length (m : Mode) (f : Fin 4→Bool) : (WeightedFactor.tagWire (tag m f)).length=6 := by
  cases m <;> rfl
theorem stack_calls (p : Phase) : stackCalls (machine p)≤6 := by
  cases p with
  | read m i f p=>rw [machine,relocate_calls];exact (DenseRowRead.stack_calls p).trans (by decide)
  | consume m i f | reset m i f=>simp [machine,stackCalls]
  | emit m f=>rw [machine,push_calls,tag_length];decide
  | done | error=>decide
def readValue (c : ℕ) (rows : Fin 4→List Bool) (i : Fin 4) : Bool:=(rows i)[c]?.getD false

def onePrice (c : ℕ):ℕ:=2*c+3+(c*(2*1+3)+4)+(2*1+3)+(2*c+3*1+5)+1+1
theorem lookup_one (m : Mode) (c : ℕ) (rows : Fin 4→List Bool) (i : Fin 4) (flags : Fin 4→Bool) (out : List Bool)
    (hc : c<(rows i).length) :
    Ticks (TM2.step machine) (onePrice c)
      (cfg (.read m i flags (.index .take)) none c rows [] out)
      (cfg (next m i (Function.update flags i (readValue c rows i))) (some (readValue c rows i)) c rows [] out) := by
  let pre:=(rows i).take c
  let x:=(rows i)[c]'hc
  let tail:=(rows i).drop (c+1)
  have hpre:pre.length=c:=by simp [pre,Nat.min_eq_left hc.le]
  have hrow:pre++[x]++tail=rows i:=by
    rw [List.append_assoc];change pre++x::tail=rows i
    have hh:=List.drop_eq_getElem_cons hc
    change (rows i).drop c=x::tail at hh
    rw [←hh];exact List.take_append_drop _ _
  have hx:readValue c rows i=x:=by simp [readValue,List.getElem?_eq_getElem hc,x]
  have h:=DenseRowRead.encoded c 1 pre [x] tail (by simp [hpre]) (by simp)
  simp only [hrow,hpre,List.length_singleton] at h
  have hr : Related (layout i) (Phase.read m i flags) (fun _=>.consume m i flags)
    (DenseRowRead.input c 1 (rows i))
    (cfg (.read m i flags (.index .take)) none c rows [] out) := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,layout,slot,cfg,owners,DenseRowRead.input,DenseRowRead.cfg,DenseRowRead.owners,RowLookup.tokens]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next (layout i) (Phase.read m i flags) (fun _=>.consume m i flags)
    DenseRowRead.machine machine (fun _=>rfl) h hr
  have he:s=owners (tokens c) rows [x] out:=by
    funext k
    have hg (j : DenseRowRead.Bank):s (slot i j)=(DenseRowRead.output c 1 (rows i) [x]).stk j:=by
      have hh:=congrFun hsv j;change (s (slot i j)).map id=_ at hh;simpa [DenseRowRead.output] using hh
    cases k with
    | col=>exact hg .row
    | flag=>exact hg .out
    | out=>apply hsf;intro j;cases j <;> simp [layout,slot]
    | data j=>
      by_cases hj:j=i
      · subst j;exact hg .table
      · exact hsf (.data j) (by intro k;cases k <;> simp [layout,slot,hj])
    | dense k=>cases k with
      | row | table | out=>apply hsf;intro j;cases j <;> simp [layout,slot]
      | horner j=>exact hg (.horner j)
      | width=>exact hg .width
      | copyScratch=>exact hg .copyScratch
      | seekWork=>exact hg .seekWork
      | seekRev=>exact hg .seekRev
  subst s
  have hEnd : TM2.step machine (cfg (.consume m i flags) none c rows [x] out)=
      some (cfg (next m i (Function.update flags i (readValue c rows i))) (some (readValue c rows i)) c rows [] out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,hx]
    funext k;cases k <;> rfl
  have hfin:=ticks_join hs (ticks_one hEnd)
  simpa [onePrice,hpre] using hfin

def filled (c : ℕ) (rows : Fin 4→List Bool) (flags : Fin 4→Bool) (i : ℕ) : Fin 4→Bool:=
  fun j=>if i≤j.val then readValue c rows j else flags j
theorem fill_step (c : ℕ) (rows : Fin 4→List Bool) (flags : Fin 4→Bool) (i : Fin 4):
    filled c rows (Function.update flags i (readValue c rows i)) (i.val+1)=filled c rows flags i.val := by
  funext j
  by_cases hj:j=i
  · subst j;simp [filled]
  · have hlt : j.val < i.val ∨ i.val < j.val:=by exact lt_or_gt_of_ne (fun h=>hj (Fin.ext h))
    rcases hlt with h|h
    · have h1 : ¬ i.val+1≤j.val:=by omega
      have h2 : ¬ i.val≤j.val:=by omega
      simp only [filled,h1,h2,ite_false,Function.update_of_ne hj]
    · have h1 : i.val+1≤j.val:=by omega
      have h2 : i.val≤j.val:=by omega
      simp only [filled,h1,h2,ite_true]
theorem read_all (m : Mode) (c : ℕ) (rows : Fin 4→List Bool) (n : ℕ) (i : Fin 4)
    (flags : Fin 4→Bool) (out : List Bool) (hi:i.val+n=4) (hc:∀ i,c<(rows i).length) :
    ∃ k≤n*(onePrice c+1),∃ z,Ticks (TM2.step machine) k
      (cfg (.read m i flags (.index .take)) none c rows [] out)
      (cfg (.emit m (filled c rows flags i.val)) z c rows [] out) := by
  induction n generalizing i flags with
  | zero=>omega
  | succ n ih=>
    have h1:=lookup_one m c rows i flags out (hc i)
    let f:=Function.update flags i (readValue c rows i)
    have hf:=fill_step c rows flags i
    by_cases h:i.val+1<4
    · let j : Fin 4:=⟨i.val+1,h⟩
      have hn:j.val+n=4:=by dsimp [j];omega
      have he:next m i f=.reset m j f:=by simp [next,h,j]
      rw [he] at h1
      have hr : TM2.step machine (cfg (.reset m j f) (some (readValue c rows i)) c rows [] out)=
          some (cfg (.read m j f (.index .take)) none c rows [] out):=rfl
      obtain ⟨k,hk,z,h2⟩:=ih j f hn
      change _ = _ at hf
      have hf' : filled c rows f j.val=filled c rows flags i.val:=hf
      rw [hf'] at h2
      refine ⟨onePrice c+1+k,by rw [Nat.succ_mul];omega,z,ticks_join (ticks_join h1 (ticks_one hr)) h2⟩
    · have hn:n=0:=by omega
      have he:next m i f=.emit m f:=by simp [next,h]
      rw [he] at h1
      have hf0 : filled c rows f (i.val+1)=f:=by
        funext j
        have hn' : ¬i.val+1≤j.val:=by omega
        simp only [filled,hn',ite_false]
      rw [hf0] at hf
      rw [hf] at h1
      exact ⟨onePrice c,by simp [hn],some (readValue c rows i),h1⟩
theorem pushBits_aux (xs : List Bool) (p : Stmt) (c : ℕ) (rows : Fin 4→List Bool) (out : List Bool) (r : Reg):
    TM2.stepAux (pushBits xs p) r (owners (tokens c) rows [] out)=
      TM2.stepAux p r (owners (tokens c) rows [] (xs.reverse++out)) := by
  induction xs generalizing out with
  | nil=>rfl
  | cons x xs ih=>
    simp only [pushBits,TM2.stepAux]
    have he:Function.update (owners (tokens c) rows [] out) .out (x::out)=owners (tokens c) rows [] (x::out):=by funext k;cases k <;> rfl
    change TM2.stepAux (pushBits xs p) r (Function.update (owners (tokens c) rows [] out) .out (x::out))=_
    rw [he,ih];simp [List.reverse_cons,List.append_assoc]
def input (m : Mode) (c : ℕ) (rows : Fin 4→List Bool) (out : List Bool):Cfg:=cfg (.read m 0 (fun _=>false) (.index .take)) none c rows [] out
def output (m : Mode) (c : ℕ) (rows : Fin 4→List Bool) (out : List Bool):Cfg:=
  ⟨none,none,owners (tokens c) rows [] ((WeightedFactor.tagWire (tag m (readValue c rows))).reverse++out)⟩
theorem encoded_tag (m : Mode) (c : ℕ) (rows : Fin 4→List Bool) (out : List Bool) (hc : ∀ i,c<(rows i).length):
    ∃ n≤4*(onePrice c+1)+2,Ticks (TM2.step machine) n (input m c rows out) (output m c rows out) := by
  obtain ⟨n,hn,z,h⟩:=read_all m c rows 4 0 (fun _=>false) out (by decide) hc
  have hF : filled c rows (fun _=>false) 0=readValue c rows:=by funext j;simp [filled]
  change Ticks (TM2.step machine) n (input m c rows out) (cfg (.emit m (filled c rows (fun _=>false) 0)) z c rows [] out) at h
  rw [hF] at h
  have h1 : TM2.step machine (cfg (.emit m (readValue c rows)) z c rows [] out)=
      some (cfg .done none c rows [] ((WeightedFactor.tagWire (tag m (readValue c rows))).reverse++out)) := by
    simp only [TM2.step,machine,cfg,pushBits_aux,TM2.stepAux]
  have h2 : TM2.step machine (cfg .done none c rows [] ((WeightedFactor.tagWire (tag m (readValue c rows))).reverse++out))=
      some (output m c rows out):=rfl
  exact ⟨n+1+1,by omega,ticks_join (ticks_join h (ticks_one h1)) (ticks_one h2)⟩
end SharpSparseBases.Algorithm.Binary.TokenTag
