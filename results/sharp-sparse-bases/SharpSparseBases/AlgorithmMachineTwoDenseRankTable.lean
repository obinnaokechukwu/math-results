module
public import SharpSparseBases.AlgorithmMachineTwoDenseRankRow
public import SharpSparseBases.AlgorithmMachineKeyRecordEmit
public import SharpSparseBases.AlgorithmMachineTwoTableRead

/-! Actual dense singleton mark matrix to original source-table
rank records. Each row and target is charged; the compact reversed
row is physically reversed, encoded as the literal original row
record, and prepended to a reversed table. The final reversal
produces the actual source row-major table wire. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDenseRankTable
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | row (j:TwoDenseRankRow.Bank) | rows | cols | copyWork
  | record (j:KeyRecordEmit.Bank) | table deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | next | copy (p:CompactCopy.Phase) | row (p:TwoDenseRankRow.Phase)
  | revRow (p:ReverseMove.Phase) | record (p:KeyRecordEmit.Phase)
  | terminal | revTable (p:ReverseMove.Phase) | done deriving DecidableEq,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def copySlot:CompactCopy.Bank→Bank | .source=>.cols | .work=>.copyWork | .out=>.row .count
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def rowLayout:Layout TwoDenseRankRow.Alphabet Alphabet:=⟨⟨Bank.row,fun _ _ h=>Bank.row.inj h⟩,fun _=>Equiv.refl Bool⟩
def revRowSlot:ReverseMove.Bank→Bank | .word=>.row (.rank .out) | .out=>.record .degree
def revRowLayout:Layout ReverseMove.Alphabet Alphabet:=⟨⟨revRowSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def recordLayout:Layout KeyRecordEmit.Alphabet Alphabet:=⟨⟨Bank.record,fun _ _ h=>Bank.record.inj h⟩,fun _=>Equiv.refl Bool⟩
def revTableSlot:ReverseMove.Bank→Bank | .word=>.record .keys | .out=>.table
def revTableLayout:Layout ReverseMove.Alphabet Alphabet:=⟨⟨revTableSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next=>.pop .rows (fun _ x=>x) (.branch Option.isSome (.load (fun _=>none) (go (.copy .take))) (go .terminal))
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.row .next) (CompactCopy.machine p)
  | .row p=>relocate rowLayout Phase.row (fun _=>.revRow .move) (TwoDenseRankRow.machine p)
  | .revRow p=>relocate revRowLayout Phase.revRow (fun _=>.record .reverse) (ReverseMove.machine p)
  | .record p=>relocate recordLayout Phase.record (fun _=>.next) (KeyRecordEmit.machine p)
  | .terminal=>.push (.record .keys) (fun _=>false) (go (.revTable .move))
  | .revTable p=>relocate revTableLayout Phase.revTable (fun _=>.done) (ReverseMove.machine p)
  | .done=>.halt
def owners (src rowOut count seed rows cols word tableRev table:List Bool):Bank→List Bool
  | .row j=>TwoDenseRankRow.owners src [] rowOut seed count j
  | .rows=>rows | .cols=>cols | .copyWork=>[]
  | .record j=>KeyRecordEmit.owners word [] tableRev j | .table=>table
def cfg (p:Phase) (src rowOut count seed rows cols word tableRev table:List Bool):Cfg:=
  ⟨some p,none,owners src rowOut count seed rows cols word tableRev table⟩
def dense (N:ℕ) (rows:List (List ℕ)):List Bool:=rows.flatMap (TwoDenseRankRow.denseRow N)
def input (N r:ℕ) (rows:List (List ℕ)):Cfg:=
  cfg .next (dense N rows) [] [] (List.replicate N false) (List.replicate rows.length false) (List.replicate r false) [] [] []
def output (N r:ℕ) (rows:List (List ℕ)):Cfg:=
  ⟨none,none,owners [] [] [] (List.replicate N false) [] (List.replicate r false) [] []
    (TwoTableRead.tableWire (rows.map PrefixRankAppend.wire))⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | row p=>rw [machine,relocate_calls];exact TwoDenseRankRow.stack_calls p
  | revRow p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | record p=>rw [machine,relocate_calls];exact KeyRecordEmit.stack_calls p
  | revTable p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | _=>decide
theorem exact_stage {K Λ:Type} [DecidableEq K] (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (fin:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Reg)
    (hc:∀ q,machine (tag q)=relocate L tag (fun _=>fin) (child q))
    {n:ℕ} {x:TM2.Cfg (fun _:K=>Bool) Λ Reg} {s:K→List Bool}
    {a:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n x ⟨none,none,s⟩) (ha:Related L tag (fun _=>fin) x a)
    (ho:project L o=s) (hf:∀ j,(∀ k,j≠L.slot k) → o j=a.stk j):
    Ticks (TM2.step machine) n a ⟨some fin,none,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>fin) child machine hc h ha
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun hp k
      have e2:=congrFun ho k
      rw [←e2] at e1
      have hh:=congrArg (List.map (L.symbols k)) e1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu

def tok (n:ℕ):List Bool:=List.replicate n false
set_option linter.unusedSimpArgs false in
theorem next_succ (N r c:ℕ) (src tableRev:List Bool):
    TM2.step machine (cfg .next src [] [] (tok N) (tok (c+1)) (tok r) [] tableRev [])=
      some (cfg (.copy .take) src [] [] (tok N) (tok c) (tok r) [] tableRev []):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,tok,List.replicate_succ,Function.update]
  funext j;cases j <;> rfl
theorem copy_run (N r c:ℕ) (src tableRev:List Bool):
    Ticks (TM2.step machine) (2*r+3)
      (cfg (.copy .take) src [] [] (tok N) (tok c) (tok r) [] tableRev [])
      (cfg (.row .next) src [] (tok r) (tok N) (tok c) (tok r) [] tableRev []):=by
  have h:=CompactCopy.encoded_copy (tok r) [] none
  simp only [tok,List.length_replicate,List.append_nil] at h
  apply exact_stage copyLayout Phase.copy (.row .next) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl
  · funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl
  · intro j hj;cases j with
    | cols=>exact (hj .source rfl).elim
    | copyWork=>exact (hj .work rfl).elim
    | row j=>cases j with
      | count=>exact (hj .out rfl).elim
      | _=>rfl
    | _=>rfl
theorem row_run (N r c:ℕ) (row:List ℕ) (tail tableRev:List Bool) (hrow:row.length=r) (h:∀ j∈row,j<N):
    Ticks (TM2.step machine) (r*(3*N+7)+3)
      (cfg (.row .next) (TwoDenseRankRow.denseRow N row++tail) [] (tok r) (tok N) (tok c) (tok r) [] tableRev [])
      (cfg (.revRow .move) tail (PrefixRankAppend.wire row).reverse [] (tok N) (tok c) (tok r) [] tableRev []):=by
  have hz:=TwoDenseRankRow.encoded N row tail h
  have he:TwoDenseRankRow.input N row tail=
    ⟨some .next,none,TwoDenseRankRow.owners (TwoDenseRankRow.denseRow N row++tail) [] [] (tok N) (tok r)⟩:=by
    simp [TwoDenseRankRow.input,TwoDenseRankRow.cfg,tok,hrow]
  rw [he,hrow] at hz
  apply exact_stage rowLayout Phase.row (.revRow .move) TwoDenseRankRow.machine (fun _=>rfl) hz
  · refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  · funext j;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | row j=>exact (hj j rfl).elim
    | _=>rfl
theorem rev_row_run (N r c:ℕ) (row:List Bool) (tail tableRev:List Bool):
    Ticks (TM2.step machine) (row.length+2)
      (cfg (.revRow .move) tail row.reverse [] (tok N) (tok c) (tok r) [] tableRev [])
      (cfg (.record .reverse) tail [] [] (tok N) (tok c) (tok r) row tableRev []):=by
  have h:=ReverseMove.encoded row.reverse [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  apply exact_stage revRowLayout Phase.revRow (.record .reverse) ReverseMove.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl
  · funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl
  · intro j hj;cases j with
    | row j=>cases j with
      | rank j=>cases j with
        | out=>exact (hj .word rfl).elim
        | _=>rfl
      | _=>rfl
    | record j=>cases j with
      | degree=>exact (hj .out rfl).elim
      | _=>rfl
    | _=>rfl
theorem record_run (N r c:ℕ) (row tail tableRev:List Bool):
    Ticks (TM2.step machine) (2*row.length+4)
      (cfg (.record .reverse) tail [] [] (tok N) (tok c) (tok r) row tableRev [])
      (cfg .next tail [] [] (tok N) (tok c) (tok r) [] ((TwoTableRead.rowRecord row).reverse++tableRev) []):=by
  have h:=KeyRecordEmit.encoded_key_record row tableRev none
  apply exact_stage recordLayout Phase.record .next KeyRecordEmit.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  · funext j;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | record j=>exact (hj j rfl).elim
    | _=>rfl
def rowPrice (N r:ℕ) (row:List ℕ):ℕ:=
  1+(2*r+3)+(r*(3*N+7)+3)+((PrefixRankAppend.wire row).length+2)+(2*(PrefixRankAppend.wire row).length+4)
def reversedTable (rows:List (List ℕ)):List Bool:=
  ((rows.map PrefixRankAppend.wire).flatMap TwoTableRead.rowRecord).reverse
theorem append_run (N r:ℕ) (rows:List (List ℕ)) (tail tableRev:List Bool)
    (h:∀ row∈rows,row.length=r ∧ ∀ j∈row,j<N):
    Ticks (TM2.step machine) ((rows.map (rowPrice N r)).sum)
      (cfg .next (dense N rows++tail) [] [] (tok N) (tok rows.length) (tok r) [] tableRev [])
      (cfg .next tail [] [] (tok N) [] (tok r) [] (reversedTable rows++tableRev) []):=by
  induction rows generalizing tableRev with
  | nil=>simp [dense,reversedTable,tok];exact .nil _
  | cons row rows ih=>
    obtain ⟨hlen,hrow⟩:=h row (by simp)
    let src:=TwoDenseRankRow.denseRow N row++(dense N rows++tail)
    let word:=PrefixRankAppend.wire row
    let tableRev':=(TwoTableRead.rowRecord word).reverse++tableRev
    have h1:=ticks_one (next_succ N r rows.length src tableRev)
    have h2:=copy_run N r rows.length src tableRev
    have h3:=row_run N r rows.length row (dense N rows++tail) tableRev hlen hrow
    have h4:=rev_row_run N r rows.length word (dense N rows++tail) tableRev
    have h5:=record_run N r rows.length word (dense N rows++tail) tableRev
    have h6:=ih tableRev' (fun q hq=>h q (by simp [hq]))
    have hz:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6
    simpa [src,word,tableRev',rowPrice,dense,reversedTable,List.append_assoc,List.reverse_append,Nat.add_assoc] using hz
set_option linter.unusedSimpArgs false in
theorem terminal_run (N r:ℕ) (tail tableRev:List Bool):
    Ticks (TM2.step machine) 2
      (cfg .next tail [] [] (tok N) [] (tok r) [] tableRev [])
      (cfg (.revTable .move) tail [] [] (tok N) [] (tok r) [] (false::tableRev) []):=by
  have h1:TM2.step machine (cfg .next tail [] [] (tok N) [] (tok r) [] tableRev [])=
      some (cfg .terminal tail [] [] (tok N) [] (tok r) [] tableRev []):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,go]
  have h2:TM2.step machine (cfg .terminal tail [] [] (tok N) [] (tok r) [] tableRev [])=
      some (cfg (.revTable .move) tail [] [] (tok N) [] (tok r) [] (false::tableRev) []):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
    funext j;cases j with | record j=>cases j <;> rfl | _=>rfl
  exact ticks_join (ticks_one h1) (ticks_one h2)
theorem reverse_table_run (N r:ℕ) (tail word:List Bool):
    Ticks (TM2.step machine) (word.length+2)
      (cfg (.revTable .move) tail [] [] (tok N) [] (tok r) [] word [])
      (cfg .done tail [] [] (tok N) [] (tok r) [] [] word.reverse):=by
  have h:=ReverseMove.encoded word [] none
  simp only [List.append_nil] at h
  apply exact_stage revTableLayout Phase.revTable .done ReverseMove.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl
  · funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl
  · intro j hj;cases j with
    | record j=>cases j with
      | keys=>exact (hj .word rfl).elim
      | _=>rfl
    | table=>exact (hj .out rfl).elim
    | _=>rfl
def price (N r:ℕ) (rows:List (List ℕ)):ℕ:=(rows.map (rowPrice N r)).sum+2+(1+(reversedTable rows).length+2)+1
theorem encoded (N r:ℕ) (rows:List (List ℕ)) (h:∀ row∈rows,row.length=r ∧ ∀ j∈row,j<N):
    Ticks (TM2.step machine) (price N r rows) (input N r rows) (output N r rows):=by
  have h0:=append_run N r rows [] [] h
  simp only [List.append_nil] at h0
  have h1:=terminal_run N r [] (reversedTable rows)
  have h2:=reverse_table_run N r [] (false::reversedTable rows)
  have h3:TM2.step machine (cfg .done [] [] [] (tok N) [] (tok r) [] [] (false::reversedTable rows).reverse)=some (output N r rows):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,output,TwoTableRead.tableWire,reversedTable,List.reverse_cons,tok]
  have hz:=ticks_join (ticks_join (ticks_join h0 h1) h2) (ticks_one h3)
  simpa [price,input,tok,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz
end SharpSparseBases.Algorithm.Binary.TwoDenseRankTable
