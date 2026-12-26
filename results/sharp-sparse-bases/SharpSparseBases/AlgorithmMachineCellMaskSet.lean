module
public import SharpSparseBases.AlgorithmMachineRecountSource

/-! Actual singleton-cell label mask from literal unary absolute
coordinate addresses. Every indexed update seeks by the actual unary
address, changes one bit to true, and restores the traversed prefix.
The original raw incidence can then be evaluated by Recount; no
prepared singleton mask is supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CellMaskSet
open Turing ConditionalTM2 CountedStackCompiler
abbrev tokens:=RowLookup.tokens
inductive Bank | row | stream | skip | work deriving DecidableEq, Repr, Fintype
inductive Phase | next | addr | seek | set | restore | done | error
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def pop (k : Bank) (p : Stmt):Stmt:=.pop k (fun _ x=>x) p
def put (k : Bank) (x : Bool) (p : Stmt):Stmt:=.push k (fun _=>x) p
def putReg (k : Bank) (p : Stmt):Stmt:=.push k (fun r=>r.getD false) p
def go (p : Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
 | .next=>pop .stream (.goto fun | some true=>.addr | some false=>.done | none=>.error)
 | .addr=>pop .stream (.branch (·=some false) (put .skip false (go .addr))
    (.branch (·=some true) (go .seek) (go .error)))
 | .seek=>pop .skip (.branch Option.isSome (pop .row (.branch Option.isSome (putReg .work (go .seek)) (go .error))) (go .set))
 | .set=>pop .row (.branch Option.isSome (put .row true (go .restore)) (go .error))
 | .restore=>pop .work (.branch Option.isSome (putReg .row (go .restore)) (go .next))
 | .done | .error=>.halt
def owners (row stream skip work : List Bool):Bank→List Bool
 | .row=>row | .stream=>stream | .skip=>skip | .work=>work
def cfg (p : Phase) (r : Reg) (row stream skip work : List Bool):Cfg:=⟨some p,r,owners row stream skip work⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤3:=by cases p <;> decide

set_option linter.unusedSimpArgs false in
theorem addr_step (row s skip : List Bool) (r : Reg):
    TM2.step machine (cfg .addr r row (false::s) skip [])=
      some (cfg .addr (some false) row s (false::skip) []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
theorem addr_run (i : ℕ) (row s skip : List Bool) (r : Reg):
    ∃ z,Ticks (TM2.step machine) i (cfg .addr r row (tokens i++s) skip [])
      (cfg .addr z row s (tokens i++skip) []) := by
  induction i generalizing skip r with
  | zero=>exact ⟨r,.nil _⟩
  | succ i ih=>
    obtain ⟨z,h⟩:=ih (false::skip) (some false)
    have hh : tokens i++false::skip=tokens (i+1)++skip:=by simp [RowLookup.tokens,List.replicate_succ',List.append_assoc]
    rw [hh] at h
    exact ⟨z,by simpa [RowLookup.tokens,List.replicate_succ] using Ticks.cons (addr_step row (tokens i++s) skip r) h⟩

set_option linter.unusedSimpArgs false in
theorem seek_step (x : Bool) (row s skip work : List Bool) (r : Reg):
    TM2.step machine (cfg .seek r (x::row) s (false::skip) work)=
      some (cfg .seek (some x) row s skip (x::work)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go,Function.update];funext k;cases k <;> rfl
theorem seek_run (pre row s work : List Bool) (r : Reg):
    ∃ z,Ticks (TM2.step machine) pre.length
      (cfg .seek r (pre++row) s (tokens pre.length) work)
      (cfg .seek z row s [] (pre.reverse++work)) := by
  induction pre generalizing work r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x pre ih=>
    obtain ⟨z,h⟩:=ih (x::work) (some x)
    exact ⟨z,by simpa [RowLookup.tokens,List.replicate_succ,List.reverse_cons,List.append_assoc] using Ticks.cons (seek_step x (pre++row) s (tokens pre.length) work r) h⟩

set_option linter.unusedSimpArgs false in
theorem restore_step (x : Bool) (row s work : List Bool) (r : Reg):
    TM2.step machine (cfg .restore r row s [] (x::work))=
      some (cfg .restore (some x) (x::row) s [] work) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go,Function.update];funext k;cases k <;> rfl
theorem restore_run (row s work : List Bool) (r : Reg):
    ∃ z,Ticks (TM2.step machine) work.length
      (cfg .restore r row s [] work)
      (cfg .restore z (work.reverse++row) s [] []) := by
  induction work generalizing row r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x work ih=>
    obtain ⟨z,h⟩:=ih (x::row) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restore_step x row s work r) h⟩

set_option linter.unusedSimpArgs false in
theorem one_addr (row s : List Bool) (i : ℕ) (hi : i<row.length) (r : Reg) :
    Ticks (TM2.step machine) (3*i+5) (cfg .next r row (Recount.addrWire i++s) [] [])
      (cfg .next none (row.set i true) s [] []) := by
  let pre:=row.take i
  let x:=row[i]'hi
  let tail:=row.drop (i+1)
  have hpre:pre.length=i:=by simp [pre,Nat.min_eq_left hi.le]
  have hrow:pre++x::tail=row:=by
    have h:=List.drop_eq_getElem_cons hi
    change row.drop i=x::tail at h
    rw [←h];exact List.take_append_drop _ _
  have h1 : TM2.step machine (cfg .next r row (Recount.addrWire i++s) [] [])=
      some (cfg .addr (some true) row (tokens i++true::s) [] []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,Recount.addrWire,RowLookup.tokens,List.append_assoc,Function.update]
    funext k;cases k <;> rfl
  obtain ⟨z,h2⟩:=addr_run i row (true::s) [] (some true)
  simp only [List.append_nil] at h2
  have h3 : TM2.step machine (cfg .addr z row (true::s) (tokens i) [])=
      some (cfg .seek (some true) row s (tokens i) []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
  obtain ⟨z2,h4⟩:=seek_run pre (x::tail) s [] (some true)
  simp only [List.append_nil,hrow,hpre] at h4
  have h5 : TM2.step machine (cfg .seek z2 (x::tail) s [] pre.reverse)=
      some (cfg .set none (x::tail) s [] pre.reverse):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go,Function.update]
  have h6 : TM2.step machine (cfg .set none (x::tail) s [] pre.reverse)=
      some (cfg .restore (some x) (true::tail) s [] pre.reverse):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
  obtain ⟨z3,h7⟩:=restore_run (true::tail) s pre.reverse (some x)
  simp only [List.reverse_reverse,List.length_reverse,hpre] at h7
  have hre : pre++true::tail=row.set i true := by
    simp [List.set_eq_take_append_cons_drop,hi,pre,tail]
  rw [hre] at h7
  have h8 : TM2.step machine (cfg .restore z3 (row.set i true) s [] [])=
      some (cfg .next none (row.set i true) s [] []):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go,Function.update]
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h1) h2) (ticks_one h3)) h4) (ticks_one h5)) (ticks_one h6)) h7) (ticks_one h8)
  convert h using 1;omega

def setAll (row : List Bool) : List ℕ→List Bool
 | []=>row
 | i::is=>setAll (row.set i true) is
def price (c : List ℕ) : ℕ:=(c.map fun i=>3*i+5).sum
theorem setAll_length (row : List Bool) (c : List ℕ) : (setAll row c).length=row.length := by
  induction c generalizing row with
  | nil=>rfl
  | cons i is ih=>simp [setAll,ih]
theorem run_addrs (row : List Bool) (c : List ℕ) (s : List Bool) (r : Reg)
    (h : ∀ i∈c,i<row.length) :
    ∃ z,Ticks (TM2.step machine) (price c) (cfg .next r row (c.flatMap Recount.addrWire++s) [] [])
      (cfg .next z (setAll row c) s [] []) := by
  induction c generalizing row r with
  | nil=>exact ⟨r,.nil _⟩
  | cons i is ih=>
    have h1:=one_addr row (is.flatMap Recount.addrWire++s) i (h i (by simp)) r
    obtain ⟨z,h2⟩:=ih (row.set i true) none (by intro j hj;simpa using h j (by simp [hj]))
    exact ⟨z,by simpa [price,setAll,List.flatMap_cons,List.append_assoc] using ticks_join h1 h2⟩
def input (row : List Bool) (c : List ℕ) : Cfg:=cfg .next none row (Recount.cellWire c) [] []
def output (row : List Bool) (c : List ℕ) : Cfg:=⟨none,some false,owners (setAll row c) [] [] []⟩
set_option linter.unusedSimpArgs false in
theorem encoded (row : List Bool) (c : List ℕ) (h : ∀ i∈c,i<row.length):
    Ticks (TM2.step machine) (price c+2) (input row c) (output row c) := by
  obtain ⟨z,h1⟩:=run_addrs row c [false] none h
  have h2 : TM2.step machine (cfg .next z (setAll row c) [false] [] [])=
      some (cfg .done (some false) (setAll row c) [] [] []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,Function.update];funext k;cases k <;> rfl
  have h3 : TM2.step machine (cfg .done (some false) (setAll row c) [] [] [])=some (output row c):=rfl
  have ht:=ticks_join (ticks_join h1 (ticks_one h2)) (ticks_one h3)
  exact ht

theorem get_setAll (row : List Bool) (c : List ℕ) (j : ℕ)
    (h : ∀ i∈c,i<row.length) :
    (setAll row c)[j]?.getD false=(decide (j∈c)||row[j]?.getD false) := by
  induction c generalizing row with
  | nil=>simp [setAll]
  | cons i is ih=>
    have hv:i<row.length:=h i (by simp)
    rw [setAll,ih _ (fun k hk=>by simpa using h k (by simp [hk]))]
    by_cases he:j=i
    · subst j;simp [List.getElem?_set_self hv]
    · have hne:i≠j:=Ne.symm he
      simp [List.getElem?_set_ne hne,he]
theorem singleton_mask (L : ℕ) (c : List ℕ) (h : ∀ i∈c,i<L) (j : ℕ) :
    (setAll (List.replicate L false) c)[j]?.getD false=decide (j∈c) := by
  rw [get_setAll _ _ _ (by simpa using h)]
  by_cases hj:j<L <;> simp [hj]

end SharpSparseBases.Algorithm.Binary.CellMaskSet
