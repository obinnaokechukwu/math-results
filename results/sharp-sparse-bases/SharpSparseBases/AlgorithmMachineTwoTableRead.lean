module
public import SharpSparseBases.AlgorithmMachineCompactRecord

/-! Actual indexed read of a row from an original h=2 table. Each
row is represented by a record containing only its actual output ranks;
the selected row is physically decoded and all consumed table bits are
restored in their original orientation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableRead
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | index | packet (j:CompactRecord.Bank) deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | next | skipStart | marker (f:Bool) | bit (f:Bool)
  | take (p:CompactRecord.Phase) | restore (p:CompactRecord.Phase) | done | error deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def layout:Layout CompactRecord.Alphabet Alphabet:=⟨⟨Bank.packet,fun _ _ h=>Bank.packet.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def savePop (p:Reg→Phase):Stmt:=.pop (.packet .source) (fun _ v=>v)
  (.branch Option.isSome (.push (.packet .save) (fun v=>v.getD false) (.goto p)) (go .error))
def machine : Phase→Stmt
  | .next=>.pop .index (fun _ v=>v) (.branch Option.isSome (go .skipStart) (go (.take .next)))
  | .skipStart=>savePop (fun v=>if v.getD false then .marker false else .error)
  | .marker f=>savePop (fun v=>if v.getD false then .bit f else if f then .next else .marker true)
  | .bit f=>savePop (fun _=>.marker f)
  | .take p=>relocate layout Phase.take (fun _=>.restore .restore) (CompactRecord.machine p)
  | .restore p=>relocate layout Phase.restore (fun _=>.done) (CompactRecord.machine p)
  | .done | .error=>.halt
def owners (idx src save row : List Bool):Bank→List Bool
  | .index=>idx | .packet j=>CompactRecord.owners src save row [] j
def cfg (p:Phase) (r:Reg) (idx src save row:List Bool):Cfg:=⟨some p,r,owners idx src save row⟩
def rowRecord (row:List Bool):List Bool:=CompactRecord.record row []
def tableWire (rows:List (List Bool)):List Bool:=rows.flatMap rowRecord++[false]
def input (i:ℕ) (rows:List (List Bool)):Cfg:=cfg .next none (List.replicate i false) (tableWire rows) [] []
def output (rows:List (List Bool)) (row:List Bool):Cfg:=⟨none,none,owners [] (tableWire rows) [] row⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | take p=>rw [machine,relocate_calls];exact CompactRecord.stack_calls p
  | restore p=>rw [machine,relocate_calls];exact CompactRecord.stack_calls p
  | _=>simp [machine,savePop,go,stackCalls]

set_option linter.unusedSimpArgs false in
private theorem skipMarker (f:Bool) (v:Bool) (idx src save:List Bool) (r:Reg):
    TM2.step machine (cfg (.marker f) r idx (v::src) save [])=
      some (cfg (if v then .bit f else if f then .next else .marker true) (some v) idx src (v::save) []):=by
  cases f <;> cases v <;> simp [machine,savePop,go,TM2.step,TM2.stepAux,cfg,owners,CompactRecord.owners,Function.update]
  all_goals funext q;cases q with
  | index=>rfl
  | packet q=>cases q <;> rfl

set_option linter.unusedSimpArgs false in
private theorem skipBit (f:Bool) (v:Bool) (idx src save:List Bool) (r:Reg):
    TM2.step machine (cfg (.bit f) r idx (v::src) save [])=
      some (cfg (.marker f) (some v) idx src (v::save) []):=by
  cases f <;> simp [machine,savePop,go,TM2.step,TM2.stepAux,cfg,owners,CompactRecord.owners,Function.update]
  all_goals funext q;cases q with
  | index=>rfl
  | packet q=>cases q <;> rfl

theorem skip_field (f:Bool) (word idx tail save:List Bool) (r:Reg):
    Ticks (TM2.step machine) (2*word.length+1)
      (cfg (.marker f) r idx (CoeffLoad.bitField word++tail) save [])
      (cfg (if f then .next else .marker true) (some false) idx tail
        ((CoeffLoad.bitField word).reverse++save) []) :=by
  induction word generalizing save r with
  | nil=>exact ticks_one (skipMarker f false idx tail save r)
  | cons b bs ih=>
    have h₁:=skipMarker f true idx (b::(CoeffLoad.bitField bs++tail)) save r
    have h₂:=skipBit f b idx (CoeffLoad.bitField bs++tail) (true::save) (some true)
    have h₃:=ih (b::true::save) (some b)
    have ht:=ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) h₃
    simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

set_option linter.unusedSimpArgs false in
theorem skip_record (row tail save:List Bool) (i:ℕ) (r:Reg):
    Ticks (TM2.step machine) (2*row.length+4)
      (cfg .next r (List.replicate (i+1) false) (rowRecord row++tail) save [])
      (cfg .next (some false) (List.replicate i false) tail ((rowRecord row).reverse++save) []) :=by
  let idx:=List.replicate i false
  let src:=rowRecord row++tail
  have h₁:TM2.step machine (cfg .next r (false::idx) src save [])=
      some (cfg .skipStart (some false) idx src save []) :=by
    simp [machine,go,TM2.step,TM2.stepAux,cfg,owners,Function.update]
    funext q;cases q <;> rfl
  have h₂:TM2.step machine (cfg .skipStart (some false) idx src save [])=
      some (cfg (.marker false) (some true) idx (CoeffLoad.bitField row.reverse++[false]++tail) (true::save) []) :=by
    simp [src,rowRecord,CompactRecord.record,CoeffLoad.bitField,machine,savePop,go,TM2.step,TM2.stepAux,cfg,owners,CompactRecord.owners,Function.update,List.append_assoc]
    funext q;cases q with
    | index=>rfl
    | packet q=>cases q <;> rfl
  have h₃:=skip_field false row.reverse idx ([false]++tail) (true::save) (some true)
  have h₄:=skip_field true [] idx tail ((CoeffLoad.bitField row.reverse).reverse++true::save) (some false)
  simp only [List.append_assoc,Bool.false_eq_true,ite_false] at h₂ h₃
  have ht:=ticks_join (ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) h₃) h₄
  simpa [idx,src,rowRecord,CompactRecord.record,CoeffLoad.bitField,List.reverse_cons,List.reverse_append,List.append_assoc,List.replicate_succ,show 2+(2*row.length+1)+1=2*row.length+4 by omega] using ht

theorem take_record (row tail save:List Bool) (r:Reg):
    Ticks (TM2.step machine) (1+(2*row.length+4))
      (cfg .next r [] (rowRecord row++tail) save [])
      (cfg (.restore .restore) (some true) [] tail ((rowRecord row).reverse++save) row) :=by
  have h₁:TM2.step machine (cfg .next r [] (rowRecord row++tail) save [])=
      some (cfg (.take .next) none [] (rowRecord row++tail) save []) :=by
    simp [machine,go,TM2.step,TM2.stepAux,cfg,owners]
  have h:=CompactRecord.record_run row [] tail save none
  have hr:Related layout Phase.take (fun _=>.restore .restore)
      (CompactRecord.cfg .next none (rowRecord row++tail) save [] [])
      (cfg (.take .next) none [] (rowRecord row++tail) save []) :=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (CompactRecord.owners (rowRecord row++tail) save [] [] j).map id=_;rw [List.map_id];rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next layout Phase.take (fun _=>.restore .restore)
    CompactRecord.machine machine (fun _=>rfl) h hr
  have he:u=owners [] tail ((rowRecord row).reverse++save) row:=by
    funext q;cases q with
    | packet q=>have h:=congrFun huv q;change (u (.packet q)).map id=_ at h;rw [List.map_id] at h;exact h
    | index=>exact huf _ (by intro q e;cases e)
  subst u
  have hu' : Ticks (TM2.step machine) (2*row.length+4)
      (cfg (.take .next) none [] (rowRecord row++tail) save [])
      (cfg (.restore .restore) (some true) [] tail ((rowRecord row).reverse++save) row):=by
    change Ticks (TM2.step machine) (2*row.length+2*([]:List Bool).length+4)
      (cfg (.take .next) none [] (rowRecord row++tail) save [])
      (cfg (.restore .restore) (some true) [] tail ((rowRecord row).reverse++save) row) at hu
    exact hu
  exact ticks_join (ticks_one h₁) hu'

theorem restore_record (src save row:List Bool):
    Ticks (TM2.step machine) (save.length+3) (cfg (.restore .restore) (some true) [] src save row)
      ⟨none,none,owners [] (save.reverse++src) [] row⟩ :=by
  have h:=CompactRecord.restore_all src save row [] (some true)
  have hr:Related layout Phase.restore (fun _=>.done)
      (CompactRecord.cfg .restore (some true) src save row [])
      (cfg (.restore .restore) (some true) [] src save row):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (CompactRecord.owners src save row [] j).map id=_;rw [List.map_id];rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next layout Phase.restore (fun _=>.done)
    CompactRecord.machine machine (fun _=>rfl) h hr
  have he:u=owners [] (save.reverse++src) [] row:=by
    funext q;cases q with
    | packet q=>have h:=congrFun huv q;change (u (.packet q)).map id=_ at h;rw [List.map_id] at h;exact h
    | index=>exact huf _ (by intro q e;cases e)
  subst u
  have hlast:TM2.step machine (cfg .done none [] (save.reverse++src) [] row)=some ⟨none,none,owners [] (save.reverse++src) [] row⟩:=rfl
  exact (by simpa only [Nat.add_assoc] using ticks_join hu (ticks_one hlast))

def skipPrice (pre:List (List Bool)):ℕ:=(pre.map fun row=>2*row.length+4).sum
theorem skip_rows (pre:List (List Bool)) (tail save:List Bool) (r:Reg):
    Ticks (TM2.step machine) (skipPrice pre)
      (cfg .next r (List.replicate pre.length false) (pre.flatMap rowRecord++tail) save [])
      (cfg .next (if pre.isEmpty then r else some false) [] tail ((pre.flatMap rowRecord).reverse++save) []) :=by
  induction pre generalizing save r with
  | nil=>exact .nil _
  | cons row pre ih=>
    have h:=skip_record row (pre.flatMap rowRecord++tail) save pre.length r
    have h':=ih ((rowRecord row).reverse++save) (some false)
    have ht:=ticks_join h h'
    simpa [skipPrice,List.replicate_succ,List.reverse_append,List.append_assoc] using ht

def price (pre:List (List Bool)) (row:List Bool):ℕ:=
    skipPrice pre+1+(2*row.length+4)+(rowRecord row++pre.flatMap rowRecord).length+3
theorem encoded_split (pre:List (List Bool)) (row:List Bool) (tail:List (List Bool)):
    Ticks (TM2.step machine) (price pre row)
      (input pre.length (pre++row::tail))
      (output (pre++row::tail) row) :=by
  let rest:=tableWire tail
  let source:=rowRecord row++rest
  let saved:=(pre.flatMap rowRecord).reverse
  have h₁:=skip_rows pre source [] none
  have h₂:=take_record row rest saved (if pre.isEmpty then none else some false)
  have h₃:=restore_record rest ((rowRecord row).reverse++saved) row
  have hT:=ticks_join (ticks_join h₁ (by simpa [saved] using h₂)) h₃
  simpa [input,output,tableWire,source,rest,saved,price,List.flatMap_append,List.reverse_append,List.append_assoc,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hT

end SharpSparseBases.Algorithm.Binary.TwoTableRead
