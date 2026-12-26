module
public import SharpSparseBases.AlgorithmMachinePrefixRankAppend

/-! Actual target-rank lookup in a raw source row of unary coded ranks.
Skip the requested number of entire source records, then parse the
selected record as a real unary token. No precomputed rank word. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowRankExtract
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | index | row | result deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | next | skipStart | skipRank | readStart | readRank | drain | done | error deriving DecidableEq,Repr,Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def go (p : Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .next=>.pop .index (fun _ x=>x) (.branch Option.isSome (go .skipStart) (go .readStart))
  | .skipStart=>.pop .row (fun _ x=>x) (.goto fun | some true=>.skipRank | _=>.error)
  | .skipRank=>.pop .row (fun _ x=>x) (.goto fun | some false=>.skipRank | some true=>.next | none=>.error)
  | .readStart=>.pop .row (fun _ x=>x) (.goto fun | some true=>.readRank | _=>.error)
  | .readRank=>.pop .row (fun _ x=>x) (.branch (fun x=>x=some false)
      (.push .result (fun _=>false) (go .readRank))
      (.goto fun | some true=>.drain | _=>.error))
  | .drain=>.pop .row (fun _ x=>x) (.branch Option.isSome (go .drain) (go .done))
  | .done | .error=>.halt
def owners (idx row result : List Bool):Bank→List Bool
  | .index=>idx | .row=>row | .result=>result
def cfg (p : Phase) (r : Reg) (idx row result : List Bool):Cfg:=⟨some p,r,owners idx row result⟩
def input (row : List ℕ) (a : ℕ):Cfg:=cfg .next none (List.replicate a false) (PrefixRankAppend.wire row) []
def output (j : ℕ):Cfg:=⟨none,none,owners [] [] (List.replicate j false)⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤2 := by cases p <;> decide
set_option linter.unusedSimpArgs false in
private theorem skip_rank (j : ℕ) (idx tail : List Bool) (r : Reg):
    Ticks (TM2.step machine) (j+1) (cfg .skipRank r idx (List.replicate j false++true::tail) [])
      (cfg .next (some true) idx tail []) := by
  induction j generalizing r with
  | zero=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,go,cfg,owners,Function.update];funext q;cases q <;> rfl
  | succ j ih=>
    have h : TM2.step machine (cfg .skipRank r idx (false::(List.replicate j false++true::tail)) [])=
        some (cfg .skipRank (some false) idx (List.replicate j false++true::tail) []) := by
      simp [machine,TM2.step,TM2.stepAux,go,cfg,owners,Function.update];funext q;cases q <;> rfl
    simpa [List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (some false))
set_option linter.unusedSimpArgs false in
private theorem skip_prefix (pre : List ℕ) (tail : List Bool) (r : Reg):
    ∃ r',Ticks (TM2.step machine) ((pre.map fun j=>j+3).sum)
      (cfg .next r (List.replicate pre.length false) (pre.flatMap Recount.addrWire++tail) [])
      (cfg .next r' [] tail []) := by
  induction pre generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons j pre ih=>
    let rest:=pre.flatMap Recount.addrWire++tail
    have h1 : TM2.step machine (cfg .next r (false::List.replicate pre.length false) (Recount.addrWire j++rest) [])=
        some (cfg .skipStart (some false) (List.replicate pre.length false) (Recount.addrWire j++rest) []) := by
      simp [machine,TM2.step,TM2.stepAux,go,cfg,owners,Function.update];funext q;cases q <;> rfl
    have h2 : TM2.step machine (cfg .skipStart (some false) (List.replicate pre.length false) (Recount.addrWire j++rest) [])=
        some (cfg .skipRank (some true) (List.replicate pre.length false) (List.replicate j false++true::rest) []) := by
      simp [machine,TM2.step,TM2.stepAux,go,cfg,owners,Function.update,Recount.addrWire,List.append_assoc]
      funext q;cases q <;> rfl
    have h3:=skip_rank j (List.replicate pre.length false) rest (some true)
    obtain ⟨z,h4⟩:=ih (some true)
    exact ⟨z,by simpa [rest,List.replicate_succ,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ticks_join (ticks_join (ticks_join (ticks_one h1) (ticks_one h2)) h3) h4⟩

set_option linter.unusedSimpArgs false in
private theorem read_rank (j saved : ℕ) (tail : List Bool) (r : Reg):
    Ticks (TM2.step machine) (j+1) (cfg .readRank r [] (List.replicate j false++true::tail) (List.replicate saved false))
      (cfg .drain (some true) [] tail (List.replicate (saved+j) false)) := by
  induction j generalizing saved r with
  | zero=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,go,cfg,owners,Function.update];funext q;cases q <;> rfl
  | succ j ih=>
    have h : TM2.step machine (cfg .readRank r [] (false::(List.replicate j false++true::tail)) (List.replicate saved false))=
        some (cfg .readRank (some false) [] (List.replicate j false++true::tail) (List.replicate (saved+1) false)) := by
      simp [machine,TM2.step,TM2.stepAux,go,cfg,owners,Function.update,List.replicate_succ];funext q;cases q <;> rfl
    simpa [List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (saved+1) (some false))
set_option linter.unusedSimpArgs false in
private theorem drain (tail result : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (tail.length+2) (cfg .drain r [] tail result) ⟨none,none,owners [] [] result⟩ := by
  induction tail generalizing r with
  | nil=>
    have h : TM2.step machine (cfg .drain r [] [] result)=some (cfg .done none [] [] result) := by simp [machine,TM2.step,TM2.stepAux,go,cfg,owners]
    exact .cons h (.cons rfl (.nil _))
  | cons a tail ih=>
    have h : TM2.step machine (cfg .drain r [] (a::tail) result)=some (cfg .drain (some a) [] tail result) := by
      simp [machine,TM2.step,TM2.stepAux,go,cfg,owners,Function.update];funext q;cases q <;> rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (some a))

set_option linter.unusedSimpArgs false in
theorem encoded_split (pre : List ℕ) (j : ℕ) (post : List ℕ) :
    Ticks (TM2.step machine) ((pre.map fun x=>x+3).sum+j+(PrefixRankAppend.wire post).length+5)
      (input (pre++j::post) pre.length) (output j) := by
  let tail:=PrefixRankAppend.wire post
  obtain ⟨r,h⟩:=skip_prefix pre (Recount.addrWire j++tail) none
  have h1 : TM2.step machine (cfg .next r [] (Recount.addrWire j++tail) [])=
      some (cfg .readStart none [] (Recount.addrWire j++tail) []) := by simp [machine,TM2.step,TM2.stepAux,go,cfg,owners]
  have h2 : TM2.step machine (cfg .readStart none [] (Recount.addrWire j++tail) [])=
      some (cfg .readRank (some true) [] (List.replicate j false++true::tail) []) := by
    simp [machine,TM2.step,TM2.stepAux,go,cfg,owners,Recount.addrWire,List.append_assoc,Function.update]
    funext q;cases q <;> rfl
  have h3:=read_rank j 0 tail (some true)
  simp only [Nat.zero_add,List.replicate_zero] at h3
  have h4:=drain tail (List.replicate j false) (some true)
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h (ticks_one h1)) (ticks_one h2)) h3) h4
  convert ht using 1 <;> simp [input,output,PrefixRankAppend.wire,tail,List.flatMap_append,List.append_assoc]; omega

theorem encoded (row : List ℕ) (a : ℕ) (ha : a<row.length):
    ∃ t ≤ 3*(PrefixRankAppend.wire row).length+5,Ticks (TM2.step machine) t (input row a) (output row[a]) := by
  have ht:(row.take a).length=a:=by simp [Nat.min_eq_left ha.le]
  have he:row=row.take a++row[a]::row.drop (a+1):=by rw [←List.drop_eq_getElem_cons ha,List.take_append_drop]
  have hp:=encoded_split (row.take a) row[a] (row.drop (a+1))
  rw [ht,←he] at hp
  refine ⟨_,?_,hp⟩
  have H : ∀ xs:List ℕ,(xs.map fun x=>x+3).sum≤2*(xs.flatMap Recount.addrWire).length := by
    intro xs;induction xs with
    | nil=>simp
    | cons x xs ih=>simp [Recount.addrWire] at ih ⊢;omega
  have hw : (PrefixRankAppend.wire row).length=
      ((row.take a).flatMap Recount.addrWire).length+row[a]+2+(PrefixRankAppend.wire (row.drop (a+1))).length := by
    calc
      (PrefixRankAppend.wire row).length = (PrefixRankAppend.wire (row.take a++row[a]::row.drop (a+1))).length :=
        congrArg (fun x=>(PrefixRankAppend.wire x).length) he
      _ = _ := by
        simp only [PrefixRankAppend.wire,List.flatMap_append,List.flatMap_cons,List.length_append,Recount.addrWire,List.length_cons,List.length_replicate,List.length_nil]
        omega
  rw [hw]
  have hh:=H (row.take a)
  omega

end SharpSparseBases.Algorithm.Binary.RowRankExtract
