module
public import SharpSparseBases.AlgorithmMachineTwoRankDenseRow
public import SharpSparseBases.AlgorithmMachineTwoResidualPrepareTape
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoRankDenseTable
open Turing ConditionalTM2 StackLinker CountedStackCompiler
inductive Bank | packet (k:CompactRecord.Bank) | row (k:TwoRankDenseRow.Bank) | dense
deriving DecidableEq,Fintype
inductive Phase | packet (q:CompactRecord.Phase) | row (q:TwoRankDenseRow.Phase)
  | restore (q:CompactRecord.Phase) | reverse (q:ReverseMove.Phase) | done
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def recLayout:Layout CompactRecord.Alphabet Alphabet:=⟨⟨Bank.packet,fun _ _ h=>Bank.packet.inj h⟩,fun _=>Equiv.refl Bool⟩
def rowSlot:TwoRankDenseRow.Bank→Bank
 | .stream=>.packet .first | k=>.row k
def rowLayout:Layout TwoRankDenseRow.Alphabet Alphabet:=⟨⟨rowSlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def revSlot:ReverseMove.Bank→Bank | .word=>.row .out | .out=>.dense
def revLayout:Layout ReverseMove.Alphabet Alphabet:=⟨⟨revSlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def afterRecord (r:Reg):Phase:=if r.getD false then .row .head else .restore .restore
def machine:Phase→Stmt
 | .packet q=>relocate recLayout .packet afterRecord (CompactRecord.machine q)
 | .row q=>relocate rowLayout .row (fun _=>.packet .next) (TwoRankDenseRow.machine q)
 | .restore q=>relocate recLayout .restore (fun _=>.reverse .move) (CompactRecord.machine q)
 | .reverse q=>relocate revLayout .reverse (fun _=>.done) (ReverseMove.machine q)
 | .done=>.halt
def owners (stream save word zero rev dense:List Bool):Bank→List Bool
 | .packet k=>CompactRecord.owners stream save word [] k
 | .row k=>TwoRankDenseRow.owners [] zero [] [] rev k
 | .dense=>dense
def cfg (p:Option Phase) (r:Reg) (stream save word zero rev dense:List Bool):Cfg:=⟨p,r,owners stream save word zero rev dense⟩
def input (tab zero:List Bool):Cfg:=cfg (some (.packet .next)) none tab [] [] zero [] []
def output (tab zero dense:List Bool):Cfg:=cfg none none tab [] [] zero [] dense
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | packet q=>rw [machine,relocate_calls];exact CompactRecord.stack_calls q
  | row q=>rw [machine,relocate_calls];exact TwoRankDenseRow.calls q
  | restore q=>rw [machine,relocate_calls];exact CompactRecord.stack_calls q
  | reverse q=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls q).trans (by decide)
  | done=>decide
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Reg→Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Reg)
    (hcode:∀ q,machine (tag q)=relocate L tag next (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Reg} {s:K→List Bool} {v:Reg}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,v,s⟩)
    (hb:Related L tag next a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some (next v),v,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag next child machine hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu
theorem record_run (word tail save zero rev:List Bool) (v:Reg):
    Ticks (TM2.step machine) (2*word.length+4)
      (cfg (some (.packet .next)) v (CompactRecord.record word []++tail) save [] zero rev [])
      (cfg (some (.row .head)) (some true) tail ((CompactRecord.record word []).reverse++save) word zero rev []):=by
  have h:=CompactRecord.record_run word [] tail save v
  simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at h
  apply stage recLayout Phase.packet afterRecord CompactRecord.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k
    change (CompactRecord.owners (CompactRecord.record word []++tail) save [] [] k).map id=_
    simp [CompactRecord.cfg]
  · funext k
    change (CompactRecord.owners tail ((CompactRecord.record word []).reverse++save) word [] k).map id=_
    simp
  · intro j hj;cases j with | packet k=>exact False.elim (hj k rfl) | _=>rfl
set_option linter.unusedSimpArgs false in
theorem row_run (xs:List ℕ) (tail save zero rev:List Bool) (h:∀j∈xs,j<zero.length):
    ∃ n≤xs.length*(7*zero.length+11)+2,Ticks (TM2.step machine) n
      (cfg (some (.row .head)) (some true) tail save (PrefixRankAppend.wire xs) zero rev [])
      (cfg (some (.packet .next)) none tail save [] zero ((xs.flatMap (fun j=>zero.set j true)).reverse++rev) []):=by
  obtain ⟨n,hn,h⟩:=TwoRankDenseRow.row xs zero rev (some true) h
  refine ⟨n,hn,?_⟩
  apply stage rowLayout Phase.row (fun _=>.packet .next) TwoRankDenseRow.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,rowLayout,rowSlot,cfg,owners,CompactRecord.owners,TwoRankDenseRow.cfg,TwoRankDenseRow.owners]
  · funext k;cases k <;> simp [project,rowLayout,rowSlot,cfg,owners,CompactRecord.owners,TwoRankDenseRow.owners]
  · intro j hj;cases j with
    | packet k=>cases k with | first=>exact False.elim (hj .stream rfl) | _=>rfl
    | row k=>cases k with | out=>exact False.elim (hj .out rfl) | _=>rfl
    | _=>rfl
theorem record_end (save zero rev:List Bool) (v:Reg):
    Ticks (TM2.step machine) 2
      (cfg (some (.packet .next)) v [false] save [] zero rev [])
      (cfg (some (.restore .restore)) (some false) [] (false::save) [] zero rev []):=by
  apply stage recLayout Phase.packet afterRecord CompactRecord.machine (fun _=>rfl) (CompactRecord.record_end [] save v)
  · refine ⟨rfl,rfl,?_⟩;funext k;change (CompactRecord.owners [false] save [] [] k).map id=_;simp [CompactRecord.cfg]
  · funext k;change (CompactRecord.owners [] (false::save) [] [] k).map id=_;simp
  · intro j hj;cases j with | packet k=>exact False.elim (hj k rfl) | _=>rfl
theorem restore_run (save zero rev:List Bool):
    Ticks (TM2.step machine) (save.length+2)
      (cfg (some (.restore .restore)) (some false) [] save [] zero rev [])
      (cfg (some (.reverse .move)) none save.reverse [] [] zero rev []):=by
  have h:=CompactRecord.restore_all [] save [] [] (some false)
  simp only [List.append_nil] at h
  apply stage recLayout Phase.restore (fun _=>.reverse .move) CompactRecord.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change (CompactRecord.owners [] save [] [] k).map id=_;simp [CompactRecord.cfg]
  · funext k;change (CompactRecord.owners save.reverse [] [] [] k).map id=_;simp
  · intro j hj;cases j with | packet k=>exact False.elim (hj k rfl) | _=>rfl
set_option linter.unusedSimpArgs false in
theorem reverse_run (tab zero rev:List Bool):
    Ticks (TM2.step machine) (rev.length+3)
      (cfg (some (.reverse .move)) none tab [] [] zero rev [])
      (output tab zero rev.reverse):=by
  have h:=ReverseMove.encoded rev [] none
  simp only [List.append_nil] at h
  have h1:Ticks (TM2.step machine) (rev.length+2) (cfg (some (.reverse .move)) none tab [] [] zero rev [])
      (cfg (some .done) none tab [] [] zero [] rev.reverse):=by
    apply stage revLayout Phase.reverse (fun _=>.done) ReverseMove.machine (fun _=>rfl) h
    · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,revLayout,revSlot,cfg,owners,ReverseMove.cfg,ReverseMove.owners,TwoRankDenseRow.owners]
    · funext k;cases k <;> simp [project,revLayout,revSlot,cfg,owners,ReverseMove.owners,TwoRankDenseRow.owners]
    · intro j hj;cases j with
      | row k=>cases k <;> first | rfl | exact False.elim (hj .word rfl)
      | dense=>exact False.elim (hj .out rfl)
      | _=>rfl
  simpa [Nat.add_assoc] using ticks_join h1 (ticks_one (show TM2.step machine (cfg (some .done) none tab [] [] zero [] rev.reverse)=some (output tab zero rev.reverse) from rfl))
def payload (zero:List Bool) (rows:List (List ℕ)):List Bool:=rows.flatMap (fun xs=>xs.flatMap (fun j=>zero.set j true))
theorem rows_run (rows:List (List ℕ)) (save zero rev:List Bool) (r:ℕ)
    (h:∀xs∈rows,xs.length=r ∧ ∀j∈xs,j<zero.length):
    ∃ n≤rows.length*(2*(r*(zero.length+2)+1)+4+r*(7*zero.length+11)+2),
      Ticks (TM2.step machine) n
        (cfg (some (.packet .next)) none (TwoTableRead.tableWire (rows.map PrefixRankAppend.wire)) save [] zero rev [])
        (cfg (some (.packet .next)) none [false]
          ((rows.flatMap (fun xs=>TwoTableRead.rowRecord (PrefixRankAppend.wire xs))).reverse++save) [] zero ((payload zero rows).reverse++rev) []):=by
  induction rows generalizing save rev with
  | nil=>exact ⟨0,by simp,by simpa [TwoTableRead.tableWire,payload] using Ticks.nil (cfg (some (.packet .next)) none [false] save [] zero rev [])⟩
  | cons xs rows ih=>
    have hx:=h xs (by simp)
    let word:=PrefixRankAppend.wire xs
    let tail:=TwoTableRead.tableWire (rows.map PrefixRankAppend.wire)
    have h1:=record_run word tail save zero rev none
    obtain ⟨n,hn,h2⟩:=row_run xs tail ((TwoTableRead.rowRecord word).reverse++save) zero rev hx.2
    obtain ⟨m,hm,h3⟩:=ih ((TwoTableRead.rowRecord word).reverse++save) ((xs.flatMap (fun j=>zero.set j true)).reverse++rev)
      (fun a ha=>h a (by simp [ha]))
    have hword:word.length≤r*(zero.length+2)+1:=by
      have h:=TwoDirectSingleton.wire_bound xs zero.length hx.2
      rwa [hx.1] at h
    refine ⟨2*word.length+4+n+m,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul];rw [hx.1] at hn;omega
    · have h12:=ticks_join h1 h2
      simpa [TwoTableRead.tableWire,List.flatMap_cons,List.reverse_append,List.append_assoc,payload,TwoTableRead.rowRecord,word,tail] using ticks_join h12 h3
def price (N R r L:ℕ):ℕ:=R*(2*(r*(N+2)+1)+4+r*(7*N+11)+2)+2+(L+2)+(R*r*N+3)
theorem zero_set_onehot (N j:ℕ) (hj:j<N):
    (List.replicate N false).set j true=TwoSingletonMaskRank.oneHot j N:=by
  have e:=TwoDirectSingleton.zero_onehot (N:=N) ⟨j,hj⟩
  rw [e]
  exact TwoDenseRankTable.singleton_bits ⟨j,hj⟩
theorem payload_eq (N:ℕ) (rows:List (List ℕ)) (h:∀xs∈rows,∀j∈xs,j<N):
    payload (List.replicate N false) rows=TwoDenseRankTable.dense N rows:=by
  unfold payload TwoDenseRankTable.dense TwoDenseRankRow.denseRow
  apply List.flatMap_congr
  intro xs hx
  apply List.flatMap_congr
  intro j hj
  exact zero_set_onehot N j (h xs hx j hj)
theorem payload_length (N r:ℕ) (rows:List (List ℕ)) (h:∀xs∈rows,xs.length=r):
    (payload (List.replicate N false) rows).length=rows.length*r*N:=by
  unfold payload
  rw [List.length_flatMap]
  induction rows with
  | nil=>simp
  | cons xs rows ih=>
    have hx:=h xs (by simp)
    have hh:=ih (fun a ha=>h a (by simp [ha]))
    have he:(xs.flatMap (fun j=>(List.replicate N false).set j true)).length=xs.length*N:=by
      simp [List.length_flatMap,List.sum_replicate]
    simp only [List.map_cons,List.sum_cons,he,hx,hh,List.length_cons,Nat.add_mul,Nat.one_mul];omega
theorem encoded (N r:ℕ) (rows:List (List ℕ)) (h:∀xs∈rows,xs.length=r ∧ ∀j∈xs,j<N):
    let tab:=TwoTableRead.tableWire (rows.map PrefixRankAppend.wire)
    ∃ n≤price N rows.length r tab.length,Ticks (TM2.step machine) n
      (input tab (List.replicate N false)) (output tab (List.replicate N false) (TwoDenseRankTable.dense N rows)):=by
  intro tab
  let zero:=List.replicate N false
  obtain ⟨n,hn,h1⟩:=rows_run rows [] zero [] r
    (by intro xs hx;have :=h xs hx;simpa [zero] using this)
  let save:=(rows.flatMap (fun xs=>TwoTableRead.rowRecord (PrefixRankAppend.wire xs))).reverse
  let rev:=(payload zero rows).reverse
  have h2:=record_end save zero rev none
  have h3:=restore_run (false::save) zero rev
  have he:(false::save).reverse=tab:=by simp [save,tab,TwoTableRead.tableWire,List.flatMap_map]
  rw [he] at h3
  have h4:=reverse_run tab zero rev
  have hf:rev.reverse=TwoDenseRankTable.dense N rows:=by simp [rev,zero,payload_eq N rows (fun xs hx=>(h xs hx).2)]
  rw [hf] at h4
  simp only [List.append_nil,List.length_replicate,zero] at h1 hn
  have hs:(false::save).length=tab.length:=by rw [←he,List.length_reverse]
  have hv:rev.length=rows.length*r*N:=by simp [rev,zero,payload_length N r rows (fun xs hx=>(h xs hx).1)]
  refine ⟨n+2+((false::save).length+2)+(rev.length+3),?_,?_⟩
  · unfold price;rw [hs,hv];omega
  · exact ticks_join (ticks_join (ticks_join h1 h2) h3) h4
open TwoSampleRowSource
theorem encoded_source {N R r:ℕ} (T:TwoTable R r N):
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    ∃ n≤price N R r tab.length,Ticks (TM2.step machine) n
      (input tab (List.replicate N false)) (output tab (List.replicate N false) (DenseRowRead.markedDense (available T) (marks T))):=by
  intro tab
  have h:=encoded N r (TwoDenseRankTable.ranks T) (TwoDenseRankTable.ranks_valid T)
  rw [TwoDenseRankTable.source_rows,TwoDenseRankTable.dense_exact] at h
  simpa [TwoDenseRankTable.ranks] using h
end SharpSparseBases.Algorithm.Binary.TwoRankDenseTable
