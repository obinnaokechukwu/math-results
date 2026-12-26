module
public import SharpSparseBases.AlgorithmMachineRecount
public import SharpSparseBases.AlgorithmMachineCompactRecord

/-! Conditional support enumeration from an original unary-rank
prefix and actual remaining-slot/alphabet counters. Prefix records are
physically read once and restored. Each unfixed slot generates every
column 0,…,N−1 by a true unary counter. The expanded support stream is
never supplied. Position is implicit in support order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawTokenStream
open Turing ConditionalTM2 CountedStackCompiler
abbrev tokens:=RowLookup.tokens
def tokenWire:=Recount.addrWire
def prefixWire (pre : List ℕ) : List Bool:=pre.flatMap tokenWire++[false]
def supportWire (xs : List ℕ) : List Bool:=true::(xs.flatMap tokenWire++[false])
def supportLists (pre : List ℕ) (N l : ℕ) : List (List ℕ):=
  (pre.map fun x=>[x])++List.replicate l (List.range N)
def wire (pre : List ℕ) (N l : ℕ) : List Bool:=(supportLists pre N l).flatMap supportWire++[false]
inductive Bank | prefix | saved | slots | alphabet | count | scratch | col | rev | out
deriving DecidableEq, Repr, Fintype
inductive Phase
 | prefix | fixed | restorePrefix | nextSlot | copyN | restoreN
 | nextCol | takeCol | restoreCol | drainCol | finish | done | error
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def pop (k : Bank) (s : Stmt) : Stmt:=.pop k (fun _ x=>x) s
def put (k : Bank) (x : Bool) (s : Stmt) : Stmt:=.push k (fun _=>x) s
def putReg (k : Bank) (s : Stmt) : Stmt:=.push k (fun r=>r.getD false) s
def go (p : Phase) : Stmt:=.goto fun _=>p
def machine : Phase→Stmt
 | .prefix=>pop .prefix (.branch Option.isSome
    (putReg .saved (.branch (·=some true) (put .rev true (put .rev true (go .fixed))) (go .restorePrefix))) (go .error))
 | .fixed=>pop .prefix (.branch Option.isSome
    (putReg .saved (putReg .rev (.branch (·=some true) (put .rev false (go .prefix)) (go .fixed)))) (go .error))
 | .restorePrefix=>pop .saved (.branch Option.isSome (putReg .prefix (go .restorePrefix)) (go .nextSlot))
 | .nextSlot=>pop .slots (.branch Option.isSome (put .rev true (go .copyN))
    (put .rev false (go .finish)))
 | .copyN=>pop .alphabet (.branch Option.isSome (putReg .scratch (go .copyN)) (go .restoreN))
 | .restoreN=>pop .scratch (.branch Option.isSome (putReg .alphabet (putReg .count (go .restoreN))) (go .nextCol))
 | .nextCol=>pop .count (.branch Option.isSome (put .rev true (go .takeCol)) (go .drainCol))
 | .takeCol=>pop .col (.branch Option.isSome (putReg .scratch (putReg .rev (go .takeCol)))
    (put .rev true (go .restoreCol)))
 | .restoreCol=>pop .scratch (.branch Option.isSome (putReg .col (go .restoreCol))
    (put .col false (go .nextCol)))
 | .drainCol=>pop .col (.branch Option.isSome (go .drainCol) (put .rev false (go .nextSlot)))
 | .finish=>pop .rev (.branch Option.isSome (putReg .out (go .finish)) (go .done))
 | .done | .error=>.halt
def owners (pre saved slots alphabet count scratch col rev out : List Bool) : Bank→List Bool
 | .prefix=>pre | .saved=>saved | .slots=>slots | .alphabet=>alphabet | .count=>count
 | .scratch=>scratch | .col=>col | .rev=>rev | .out=>out
def cfg (p : Phase) (r : Reg) (pre saved slots alphabet count scratch col rev out : List Bool):Cfg:=
  ⟨some p,r,owners pre saved slots alphabet count scratch col rev out⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤4:=by cases p <;> decide

-- Before the fixed-prefix scan finishes, remaining slots and alphabet
-- remain completely framed.
set_option linter.unusedSimpArgs false in
theorem fixed_step (s saved slots A rev : List Bool) (r : Reg) :
    TM2.step machine (cfg .fixed r (false::s) saved slots A [] [] [] rev [])=
      some (cfg .fixed (some false) s (false::saved) slots A [] [] [] (false::rev) []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,putReg,go,Function.update];funext k;cases k <;> rfl

theorem fixed_run (j : ℕ) (s saved slots A rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) j (cfg .fixed r (tokens j++s) saved slots A [] [] [] rev [])
      (cfg .fixed z s (tokens j++saved) slots A [] [] [] (tokens j++rev) []) := by
  induction j generalizing saved rev r with
  | zero=>exact ⟨r,.nil _⟩
  | succ j ih=>
    obtain ⟨z,h⟩:=ih (false::saved) (false::rev) (some false)
    have he (s : List Bool) : tokens j++false::s=tokens (j+1)++s := by simp [RowLookup.tokens,List.replicate_succ',List.append_assoc]
    rw [he,he] at h
    exact ⟨z,by simpa [RowLookup.tokens,List.replicate_succ] using Ticks.cons (fixed_step (tokens j++s) saved slots A rev r) h⟩

set_option linter.unusedSimpArgs false in
theorem one_fixed (j : ℕ) (s saved slots A rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (j+2)
      (cfg .prefix r (tokenWire j++s) saved slots A [] [] [] rev [])
      (cfg .prefix (some true) s ((tokenWire j).reverse++saved) slots A [] [] [] ((supportWire [j]).reverse++rev) []) := by
  have h1 : TM2.step machine (cfg .prefix r (tokenWire j++s) saved slots A [] [] [] rev [])=
      some (cfg .fixed (some true) (tokens j++true::s) (true::saved) slots A [] [] [] (true::true::rev) []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,putReg,go,Function.update,tokenWire,Recount.addrWire,tokens,List.append_assoc]
    funext k;cases k <;> rfl
  obtain ⟨z,h2⟩:=fixed_run j (true::s) (true::saved) slots A (true::true::rev) (some true)
  have h3 : TM2.step machine (cfg .fixed z (true::s) (tokens j++true::saved) slots A [] [] [] (tokens j++true::true::rev) [])=
      some (cfg .prefix (some true) s ((tokenWire j).reverse++saved) slots A [] [] [] ((supportWire [j]).reverse++rev) []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,putReg,go,Function.update,tokenWire,Recount.addrWire,supportWire,tokens,List.reverse_append,List.append_assoc]
    funext k;cases k <;> rfl
  have h:=ticks_join (ticks_one h1) (ticks_join h2 (ticks_one h3))
  convert h using 1;omega

def fixedPrice (pre : List ℕ):ℕ := (pre.map fun j=>j+2).sum
theorem fixed_all (pre : List ℕ) (s saved slots A rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) (fixedPrice pre)
      (cfg .prefix r (pre.flatMap tokenWire++s) saved slots A [] [] [] rev [])
      (cfg .prefix z s ((pre.flatMap tokenWire).reverse++saved) slots A [] [] []
        (((pre.map fun x=>[x]).flatMap supportWire).reverse++rev) []) := by
  induction pre generalizing saved rev r with
  | nil=>exact ⟨r,.nil _⟩
  | cons j pre ih=>
    have h1:=one_fixed j (pre.flatMap tokenWire++s) saved slots A rev r
    obtain ⟨z,h2⟩:=ih ((tokenWire j).reverse++saved) ((supportWire [j]).reverse++rev) (some true)
    exact ⟨z,by simpa [fixedPrice,List.flatMap_cons,List.reverse_append,List.append_assoc] using ticks_join h1 h2⟩

set_option linter.unusedSimpArgs false in
theorem restore_prefix_step (x : Bool) (s saved slots A rev : List Bool) (r : Reg) :
    TM2.step machine (cfg .restorePrefix r s (x::saved) slots A [] [] [] rev [])=
      some (cfg .restorePrefix (some x) (x::s) saved slots A [] [] [] rev []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go,Function.update];funext k;cases k <;> rfl

theorem restore_prefix_run (s saved slots A rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) saved.length
      (cfg .restorePrefix r s saved slots A [] [] [] rev [])
      (cfg .restorePrefix z (saved.reverse++s) [] slots A [] [] [] rev []) := by
  induction saved generalizing s r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x saved ih=>
    obtain ⟨z,h⟩:=ih (x::s) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restore_prefix_step x s saved slots A rev r) h⟩

def prePrice (pre : List ℕ) : ℕ:=fixedPrice pre+(prefixWire pre).length+2
set_option linter.unusedSimpArgs false in
theorem prefix_run (pre : List ℕ) (slots A : List Bool):
    Ticks (TM2.step machine) (prePrice pre)
      (cfg .prefix none (prefixWire pre) [] slots A [] [] [] [] [])
      (cfg .nextSlot none (prefixWire pre) [] slots A [] [] [] (((pre.map fun x=>[x]).flatMap supportWire).reverse) []) := by
  let rev:=((pre.map fun x=>[x]).flatMap supportWire).reverse
  obtain ⟨z,h1⟩:=fixed_all pre [false] [] slots A [] none
  simp only [List.append_nil] at h1
  have h2 : TM2.step machine (cfg .prefix z [false] ((pre.flatMap tokenWire).reverse) slots A [] [] [] rev [])=
      some (cfg .restorePrefix (some false) [] (prefixWire pre).reverse slots A [] [] [] rev []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go,Function.update,prefixWire,List.reverse_append]
    funext k;cases k <;> rfl
  obtain ⟨z2,h3⟩:=restore_prefix_run [] (prefixWire pre).reverse slots A rev (some false)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h3
  have h4 : TM2.step machine (cfg .restorePrefix z2 (prefixWire pre) [] slots A [] [] [] rev [])=
      some (cfg .nextSlot none (prefixWire pre) [] slots A [] [] [] rev []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go]
  have h:=ticks_join (ticks_join (ticks_join h1 (ticks_one h2)) h3) (ticks_one h4)
  rw [show fixedPrice pre+1+(prefixWire pre).length+1=prePrice pre by unfold prePrice;omega] at h
  exact h

def active (p : Phase) (r : Reg) (pre slots A count scratch col rev : List Bool):Cfg:=
  cfg p r pre [] slots A count scratch col rev []
set_option linter.unusedSimpArgs false in
theorem copyN_step (x : Bool) (pre slots A scratch rev : List Bool) (r : Reg) :
    TM2.step machine (active .copyN r pre slots (x::A) [] scratch [] rev)=
      some (active .copyN (some x) pre slots A [] (x::scratch) [] rev) := by
  simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,putReg,go,Function.update];funext k;cases k <;> rfl
theorem copyN_run (pre slots A scratch rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) A.length
      (active .copyN r pre slots A [] scratch [] rev)
      (active .copyN z pre slots [] [] (A.reverse++scratch) [] rev) := by
  induction A generalizing scratch r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x A ih=>
    obtain ⟨z,h⟩:=ih (x::scratch) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (copyN_step x pre slots A scratch rev r) h⟩
set_option linter.unusedSimpArgs false in
theorem restoreN_step (x : Bool) (pre slots A count scratch rev : List Bool) (r : Reg) :
    TM2.step machine (active .restoreN r pre slots A count (x::scratch) [] rev)=
      some (active .restoreN (some x) pre slots (x::A) (x::count) scratch [] rev) := by
  simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,putReg,go,Function.update];funext k;cases k <;> rfl
theorem restoreN_run (pre slots A count scratch rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) scratch.length
      (active .restoreN r pre slots A count scratch [] rev)
      (active .restoreN z pre slots (scratch.reverse++A) (scratch.reverse++count) [] [] rev) := by
  induction scratch generalizing A count r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (x::A) (x::count) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreN_step x pre slots A count xs rev r) h⟩
set_option linter.unusedSimpArgs false in
theorem copy_alphabet (pre slots A rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*A.length+2)
      (active .copyN r pre slots A [] [] [] rev)
      (active .nextCol none pre slots A A [] [] rev) := by
  obtain ⟨z,h1⟩:=copyN_run pre slots A [] rev r
  simp only [List.append_nil] at h1
  have h2 : TM2.step machine (active .copyN z pre slots [] [] A.reverse [] rev)=
      some (active .restoreN none pre slots [] [] A.reverse [] rev) := by
    simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,putReg,go]
  obtain ⟨z2,h3⟩:=restoreN_run pre slots [] [] A.reverse rev none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h3
  have h4 : TM2.step machine (active .restoreN z2 pre slots A A [] [] rev)=
      some (active .nextCol none pre slots A A [] [] rev) := by
    simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,putReg,go]
  have h:=ticks_join (ticks_join (ticks_join h1 (ticks_one h2)) h3) (ticks_one h4)
  convert h using 1;omega

set_option linter.unusedSimpArgs false in
theorem takeCol_step (x : Bool) (pre slots A count scratch col rev : List Bool) (r : Reg) :
    TM2.step machine (active .takeCol r pre slots A count scratch (x::col) rev)=
      some (active .takeCol (some x) pre slots A count (x::scratch) col (x::rev)) := by
  simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,putReg,go,Function.update];funext k;cases k <;> rfl
theorem takeCol_run (pre slots A count scratch col rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) col.length
      (active .takeCol r pre slots A count scratch col rev)
      (active .takeCol z pre slots A count (col.reverse++scratch) [] (col.reverse++rev)) := by
  induction col generalizing scratch rev r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (x::scratch) (x::rev) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (takeCol_step x pre slots A count scratch xs rev r) h⟩
set_option linter.unusedSimpArgs false in
theorem restoreCol_step' (x : Bool) (pre slots A count scratch col rev : List Bool) (r : Reg) :
    TM2.step machine (active .restoreCol r pre slots A count (x::scratch) col rev)=
      some (active .restoreCol (some x) pre slots A count scratch (x::col) rev) := by
  simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,putReg,go,Function.update];funext k;cases k <;> rfl
theorem restoreCol_run (pre slots A count scratch col rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) scratch.length
      (active .restoreCol r pre slots A count scratch col rev)
      (active .restoreCol z pre slots A count [] (scratch.reverse++col) rev) := by
  induction scratch generalizing col r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (x::col) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreCol_step' x pre slots A count xs col rev r) h⟩
set_option linter.unusedSimpArgs false in
theorem one_col (j : ℕ) (x : Bool) (pre slots A count rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*j+3)
      (active .nextCol r pre slots A (x::count) [] (tokens j) rev)
      (active .nextCol none pre slots A count [] (tokens (j+1)) ((tokenWire j).reverse++rev)) := by
  have h1 : TM2.step machine (active .nextCol r pre slots A (x::count) [] (tokens j) rev)=
      some (active .takeCol (some x) pre slots A count [] (tokens j) (true::rev)) := by
    simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
  obtain ⟨z,h2⟩:=takeCol_run pre slots A count [] (tokens j) (true::rev) (some x)
  simp only [List.append_nil] at h2
  have h3 : TM2.step machine (active .takeCol z pre slots A count (tokens j).reverse [] ((tokens j).reverse++true::rev))=
      some (active .restoreCol none pre slots A count (tokens j).reverse [] ((tokenWire j).reverse++rev)) := by
    simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,put,go,tokenWire,Recount.addrWire,tokens,RowLookup.tokens,List.reverse_append,List.append_assoc,Function.update]
    funext k;cases k <;> rfl
  obtain ⟨z2,h4⟩:=restoreCol_run pre slots A count (tokens j).reverse [] ((tokenWire j).reverse++rev) none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h4
  have h5 : TM2.step machine (active .restoreCol z2 pre slots A count [] (tokens j) ((tokenWire j).reverse++rev))=
      some (active .nextCol none pre slots A count [] (tokens (j+1)) ((tokenWire j).reverse++rev)) := by
    simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,put,go,tokens,List.replicate_succ,Function.update];funext k;cases k <;> rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h1) h2) (ticks_one h3)) h4) (ticks_one h5)
  simp only [RowLookup.tokens,List.length_replicate] at h
  rw [show 1+j+1+j+1=2*j+3 by omega] at h
  exact h

def colPrice (j n : ℕ) : ℕ:=((List.range' j n).map (fun v=>2*v+3)).sum
theorem cols_run (j n : ℕ) (pre slots A rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) (colPrice j n)
      (active .nextCol r pre slots A (tokens n) [] (tokens j) rev)
      (active .nextCol z pre slots A [] [] (tokens (j+n)) (((List.range' j n).flatMap tokenWire).reverse++rev)) := by
  induction n generalizing j rev r with
  | zero=>exact ⟨r,by simp [colPrice];exact .nil _⟩
  | succ n ih=>
    have h1:=one_col j false pre slots A (tokens n) rev r
    obtain ⟨z,h2⟩:=ih (j+1) ((tokenWire j).reverse++rev) none
    have hlen:j+1+n=j+(n+1):=by omega
    rw [hlen] at h2
    refine ⟨z,?_⟩
    simpa [colPrice,List.range'_succ,List.flatMap_cons,List.reverse_append,List.append_assoc,RowLookup.tokens,List.replicate_succ] using ticks_join h1 h2

set_option linter.unusedSimpArgs false in
theorem drainCol_step (x : Bool) (pre slots A col rev : List Bool) (r : Reg) :
    TM2.step machine (active .drainCol r pre slots A [] [] (x::col) rev)=
      some (active .drainCol (some x) pre slots A [] [] col rev) := by
  simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,go,Function.update];funext k;cases k <;> rfl
theorem drainCol_run (pre slots A col rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) col.length
      (active .drainCol r pre slots A [] [] col rev)
      (active .drainCol z pre slots A [] [] [] rev) := by
  induction col generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>obtain ⟨z,h⟩:=ih (some x);exact ⟨z,Ticks.cons (drainCol_step x pre slots A xs rev r) h⟩

def slotPrice (N : ℕ) : ℕ:=3*N+colPrice 0 N+5
set_option linter.unusedSimpArgs false in
theorem one_slot (N : ℕ) (x : Bool) (pre slots rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (slotPrice N)
      (active .nextSlot r pre (x::slots) (tokens N) [] [] [] rev)
      (active .nextSlot none pre slots (tokens N) [] [] [] ((supportWire (List.range N)).reverse++rev)) := by
  have h1 : TM2.step machine (active .nextSlot r pre (x::slots) (tokens N) [] [] [] rev)=
      some (active .copyN (some x) pre slots (tokens N) [] [] [] (true::rev)) := by
    simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
  have h2:=copy_alphabet pre slots (tokens N) (true::rev) (some x)
  obtain ⟨z,h3⟩:=cols_run 0 N pre slots (tokens N) (true::rev) none
  simp only [Nat.zero_add,tokens,RowLookup.tokens,List.replicate_zero] at h3
  let rr:=((List.range' 0 N).flatMap tokenWire).reverse++true::rev
  have h4 : TM2.step machine (active .nextCol z pre slots (tokens N) [] [] (tokens N) rr)=
      some (active .drainCol none pre slots (tokens N) [] [] (tokens N) rr) := by
    simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,put,go]
  obtain ⟨z2,h5⟩:=drainCol_run pre slots (tokens N) (tokens N) rr none
  have h6 : TM2.step machine (active .drainCol z2 pre slots (tokens N) [] [] [] rr)=
       some (active .nextSlot none pre slots (tokens N) [] [] [] ((supportWire (List.range N)).reverse++rev)) := by
    simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,put,go,rr,supportWire,List.reverse_append,List.append_assoc,List.range_eq_range',Function.update]
    funext k;cases k <;> rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h1) h2) h3) (ticks_one h4)) h5) (ticks_one h6)
  simp only [RowLookup.tokens,List.length_replicate] at h
  rw [show 1+(2*N+2)+colPrice 0 N+1+N+1=slotPrice N by unfold slotPrice;omega] at h
  exact h

theorem slots_run (N l : ℕ) (pre rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) (l*slotPrice N)
      (active .nextSlot r pre (tokens l) (tokens N) [] [] [] rev)
      (active .nextSlot z pre [] (tokens N) [] [] [] (((List.replicate l (List.range N)).flatMap supportWire).reverse++rev)) := by
  induction l generalizing rev r with
  | zero=>exact ⟨r,by simp;exact .nil _⟩
  | succ l ih=>
    have h1:=one_slot N false pre (tokens l) rev r
    obtain ⟨z,h2⟩:=ih ((supportWire (List.range N)).reverse++rev) none
    exact ⟨z,by simpa [Nat.succ_mul,Nat.add_comm,List.replicate_succ,List.flatMap_cons,List.reverse_append,List.append_assoc,RowLookup.tokens] using ticks_join h1 h2⟩

set_option linter.unusedSimpArgs false in
theorem finish_step (x : Bool) (pre A rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .finish r pre [] [] A [] [] [] (x::rev) out)=
      some (cfg .finish (some x) pre [] [] A [] [] [] rev (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go,Function.update];funext k;cases k <;> rfl
theorem finish_run (pre A rev out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) rev.length
      (cfg .finish r pre [] [] A [] [] [] rev out)
      (cfg .finish z pre [] [] A [] [] [] [] (rev.reverse++out)) := by
  induction rev generalizing out r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (x::out) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (finish_step x pre A xs out r) h⟩
def input (pre : List ℕ) (N l : ℕ) : Cfg:=cfg .prefix none (prefixWire pre) [] (tokens l) (tokens N) [] [] [] [] []
def output (pre : List ℕ) (N l : ℕ) : Cfg:=⟨none,none,owners (prefixWire pre) [] [] (tokens N) [] [] [] [] (wire pre N l)⟩
def totalPrice (pre : List ℕ) (N l : ℕ) : ℕ:=prePrice pre+l*slotPrice N+(wire pre N l).length+3
set_option linter.unusedSimpArgs false in
theorem encoded_stream (pre : List ℕ) (N l : ℕ) :
    Ticks (TM2.step machine) (totalPrice pre N l) (input pre N l) (output pre N l) := by
  have h1:=prefix_run pre (tokens l) (tokens N)
  obtain ⟨z,h2⟩:=slots_run N l (prefixWire pre) (((pre.map fun x=>[x]).flatMap supportWire).reverse) none
  have hrev : (((List.replicate l (List.range N)).flatMap supportWire).reverse++((pre.map fun x=>[x]).flatMap supportWire).reverse)=
      ((supportLists pre N l).flatMap supportWire).reverse := by simp [supportLists,List.flatMap_append,List.reverse_append]
  rw [hrev] at h2
  have h3 : TM2.step machine (active .nextSlot z (prefixWire pre) [] (tokens N) [] [] [] ((supportLists pre N l).flatMap supportWire).reverse)=
      some (cfg .finish none (prefixWire pre) [] [] (tokens N) [] [] [] (wire pre N l).reverse []) := by
    simp [TM2.step,TM2.stepAux,machine,active,cfg,owners,pop,put,go,wire,List.reverse_append,Function.update]
    funext k;cases k <;> rfl
  obtain ⟨z2,h4⟩:=finish_run (prefixWire pre) (tokens N) (wire pre N l).reverse [] none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h4
  have h5 : TM2.step machine (cfg .finish z2 (prefixWire pre) [] [] (tokens N) [] [] [] [] (wire pre N l))=
      some (cfg .done none (prefixWire pre) [] [] (tokens N) [] [] [] [] (wire pre N l)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go]
  have h6 : TM2.step machine (cfg .done none (prefixWire pre) [] [] (tokens N) [] [] [] [] (wire pre N l))=
      some (output pre N l):=rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) (ticks_one h3)) h4) (ticks_one h5)) (ticks_one h6)
  rw [show prePrice pre+l*slotPrice N+1+(wire pre N l).length+1+1=totalPrice pre N l by unfold totalPrice;omega] at h
  exact h

end SharpSparseBases.Algorithm.Binary.RawTokenStream
