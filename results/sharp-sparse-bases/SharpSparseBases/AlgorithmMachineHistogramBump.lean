module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic

/-! Actual unary multiplicity-table increment. Each counter is a true
run terminated by false. A unary rank skips complete counters, the
selected counter obtains one real new token, and the prefix is restored. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.HistogramBump
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | index | table | saved deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | index | skip | restore | done | error deriving DecidableEq,Repr,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def go (p : Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .index=>.pop .index (fun _ x=>x) (.branch Option.isSome (go .skip)
      (.push .table (fun _=>true) (go .restore)))
  | .skip=>.pop .table (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun x=>x.getD false) (.goto fun x=>if x.getD false then .skip else .index)) (go .error))
  | .restore=>.pop .saved (fun _ x=>x) (.branch Option.isSome
      (.push .table (fun x=>x.getD false) (go .restore)) (go .done))
  | .done | .error=>.halt
def owners (idx table saved : List Bool):Bank→List Bool | .index=>idx | .table=>table | .saved=>saved
def cfg (p : Phase) (r : Reg) (idx table saved : List Bool):Cfg:=⟨some p,r,owners idx table saved⟩
def counter (c : ℕ):List Bool:=List.replicate c true++[false]
def wire (cs : List ℕ):List Bool:=cs.flatMap counter
def bump : List ℕ→ℕ→List ℕ
  | [],_=>[] | c::cs,0=>(c+1)::cs | c::cs,j+1=>c::bump cs j
theorem bump_length (cs : List ℕ) (j : ℕ) : (bump cs j).length=cs.length := by
  induction cs generalizing j <;> cases j <;> simp_all [bump]
theorem wire_append (cs ds : List ℕ):wire (cs++ds)=wire cs++wire ds:=by simp [wire]
theorem stack_calls (p : Phase):stackCalls (machine p)≤2 := by cases p <;> decide
set_option linter.unusedSimpArgs false in
private theorem skip_counter (c : ℕ) (idx tail saved : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (c+1)
      (cfg .skip r idx (counter c++tail) saved)
      (cfg .index (some false) idx tail ((counter c).reverse++saved)) := by
  induction c generalizing saved r with
  | zero=>
    apply ticks_one
    simp [counter,machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update];funext q;cases q <;> rfl
  | succ c ih=>
    have h : TM2.step machine (cfg .skip r idx (counter (c+1)++tail) saved)=
        some (cfg .skip (some true) idx (counter c++tail) (true::saved)) := by
      simp [counter,machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,List.replicate_succ];funext q;cases q <;> rfl
    simpa [counter,List.replicate_succ,List.reverse_append,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons h (ih (true::saved) (some true))

set_option linter.unusedSimpArgs false in
private theorem skip_prefix (pre : List ℕ) (table saved : List Bool) (r : Reg) :
    ∃ r',Ticks (TM2.step machine) (pre.length+(wire pre).length)
      (cfg .index r (List.replicate pre.length false) (wire pre++table) saved)
      (cfg .index r' [] table ((wire pre).reverse++saved)) := by
  induction pre generalizing saved r with
  | nil=>exact ⟨r,.nil _⟩
  | cons c pre ih=>
    have h : TM2.step machine (cfg .index r (List.replicate (c::pre).length false)
          (wire (c::pre)++table) saved)=
        some (cfg .skip (some false) (List.replicate pre.length false)
          (counter c++(wire pre++table)) saved) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,wire,List.replicate_succ,List.append_assoc]
      funext q;cases q <;> rfl
    have hs:=skip_counter c (List.replicate pre.length false) (wire pre++table) saved (some false)
    obtain ⟨z,hz⟩:=ih ((counter c).reverse++saved) (some false)
    have ht:=ticks_join (ticks_join (ticks_one h) hs) hz
    exact ⟨z,by simpa [wire,counter,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht⟩
set_option linter.unusedSimpArgs false in
private theorem restore (saved table : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (saved.length+2)
      (cfg .restore r [] table saved) ⟨none,none,owners [] (saved.reverse++table) []⟩ := by
  induction saved generalizing table r with
  | nil=>
    have h:TM2.step machine (cfg .restore r [] table [])=some (cfg .done none [] table []) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
    exact .cons h (.cons rfl (.nil _))
  | cons a saved ih=>
    have h:TM2.step machine (cfg .restore r [] table (a::saved))=some (cfg .restore (some a) [] (a::table) saved) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update];funext q;cases q <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (a::table) (some a))

theorem bump_split (pre : List ℕ) (c : ℕ) (tail : List ℕ) :
    bump (pre++c::tail) pre.length=pre++(c+1)::tail := by
  induction pre with
  | nil=>rfl
  | cons x pre ih=>simp [bump,ih]
theorem bump_take (cs : List ℕ) (j : ℕ) (hj : j<cs.length) :
    bump cs j=cs.take j++(cs[j]+1)::cs.drop (j+1) := by
  have htake:(cs.take j).length=j:=by simp [Nat.min_eq_left hj.le]
  have h : cs=cs.take j++cs[j]::cs.drop (j+1):=by
    rw [←List.drop_eq_getElem_cons hj,List.take_append_drop]
  calc
    bump cs j = bump (cs.take j++cs[j]::cs.drop (j+1)) j := congrArg (fun x=>bump x j) h
    _ = _ := by simpa only [htake] using bump_split (cs.take j) cs[j] (cs.drop (j+1))

set_option linter.unusedSimpArgs false in
theorem encoded_split (pre : List ℕ) (c : ℕ) (tail : List ℕ) (r : Reg):
    Ticks (TM2.step machine) (pre.length+2*(wire pre).length+3)
      (cfg .index r (List.replicate pre.length false) (wire (pre++c::tail)) [])
      ⟨none,none,owners [] (wire (pre++(c+1)::tail)) []⟩ := by
  obtain ⟨z,h⟩:=skip_prefix pre (wire (c::tail)) [] r
  simp only [List.append_nil] at h
  have hstep : TM2.step machine (cfg .index z [] (wire (c::tail)) (wire pre).reverse)=
      some (cfg .restore none [] (wire ((c+1)::tail)) (wire pre).reverse) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,wire,counter,List.replicate_succ]
    funext q;cases q <;> rfl
  have hrestore:=restore (wire pre).reverse (wire ((c+1)::tail)) none
  simp only [List.reverse_reverse,List.length_reverse] at hrestore
  have ht:=ticks_join (ticks_join h (ticks_one hstep)) hrestore
  rw [wire_append,wire_append]
  convert ht using 1
  omega

theorem encoded (cs : List ℕ) (j : ℕ) (hj : j<cs.length) (r : Reg):
    Ticks (TM2.step machine) (j+2*(wire (cs.take j)).length+3)
      (cfg .index r (List.replicate j false) (wire cs) [])
      ⟨none,none,owners [] (wire (bump cs j)) []⟩ := by
  have htake:(cs.take j).length=j:=by simp [Nat.min_eq_left hj.le]
  have h : cs=cs.take j++cs[j]::cs.drop (j+1):=by
    rw [←List.drop_eq_getElem_cons hj,List.take_append_drop]
  have ht:=encoded_split (cs.take j) cs[j] (cs.drop (j+1)) r
  rw [htake,←h,←bump_take cs j hj] at ht
  exact ht

end SharpSparseBases.Algorithm.Binary.HistogramBump
