module
public import SharpSparseBases.AlgorithmMachineKeyFlatten
public import SharpSparseBases.AlgorithmMachineCompactRow

/-! Physically derive the flat degree table and unary count from one
compact stored key list. The compact key list is restored for the
compact wire builder; each key contributes one real count token. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactKeyTable
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | keys | saved | word | dummy | rev | table | count deriving DecidableEq, Repr, Fintype
inductive Phase | read (p : CompactRecord.Phase) | flatten (p : KeyFlatten.Phase) | count
  | restore (p : CompactRecord.Phase) | sentinel | emit | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def readSlot : CompactRecord.Bank→Bank
  | .source=>.keys | .save=>.saved | .first=>.word | .second=>.dummy
def readLayout : Layout CompactRecord.Alphabet Alphabet :=
  ⟨⟨readSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def flatSlot : KeyFlatten.Bank→Bank
  | .word=>.word | .rev=>.rev
def flatLayout : Layout KeyFlatten.Alphabet Alphabet :=
  ⟨⟨flatSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def readFinish (r : Reg) : Phase := if r=some true then .flatten .start else .restore .restore
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .read p=>relocate readLayout Phase.read readFinish (CompactRecord.machine p)
  | .flatten p=>relocate flatLayout Phase.flatten (fun _=>.count) (KeyFlatten.machine p)
  | .restore p=>relocate readLayout Phase.restore (fun _=>.sentinel) (CompactRecord.machine p)
  | .count=>.push .count (fun _=>false) (go (.read .next))
  | .sentinel=>.push .rev (fun _=>false) (go .emit)
  | .emit=>.pop .rev (fun _ x=>x) (.branch Option.isSome (.push .table (fun x=>x.getD false) (go .emit)) (go .done))
  | .done=>.halt

def owners (keys save word dummy rev table count : List Bool) : Bank→List Bool
  | .keys=>keys | .saved=>save | .word=>word | .dummy=>dummy | .rev=>rev | .table=>table | .count=>count
def cfg (p : Phase) (r : Reg) (keys save word dummy rev table count : List Bool) : Cfg :=
  ⟨some p,r,owners keys save word dummy rev table count⟩

def input (keys save rev count : List Bool) (r : Reg) : Cfg :=
  cfg (.read .next) r keys save [] [] rev [] count

def output (keys table count : List Bool) : Cfg := ⟨none,none,owners keys [] [] [] [] table count⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | read p | restore p=>rw [machine,relocate_calls];exact CompactRecord.stack_calls p
  | flatten p=>rw [machine,relocate_calls];exact (KeyFlatten.stack_calls p).trans (by decide)
  | count | sentinel | emit | done=>decide

private theorem readGet {s : Bank→List Bool} {t : CompactRecord.Bank→List Bool}
    (h : project readLayout s=t) (k : CompactRecord.Bank) : s (readSlot k)=t k := by
  have hh:=congrFun h k;change (s (readSlot k)).map id=t k at hh;simpa using hh
private theorem flatGet {s : Bank→List Bool} {t : KeyFlatten.Bank→List Bool}
    (h : project flatLayout s=t) (k : KeyFlatten.Bank) : s (flatSlot k)=t k := by
  have hh:=congrFun h k;change (s (flatSlot k)).map id=t k at hh;simpa using hh

set_option linter.unusedSimpArgs false in
private theorem countStep (keys save rev count : List Bool) (r : Reg) :
    TM2.step machine (cfg .count r keys save [] [] rev [] count)=
      some (input keys save rev (false::count) r) := by
  simp [TM2.step,TM2.stepAux,machine,input,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

def onePrice (b : ℕ) (q : Degree) : ℕ :=
  2*(AddressPair.degreeSingle b q).length+4+((2*b+2)*q.length+3)+1

theorem one_key (b : ℕ) (q : Degree) (tail save rev count : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (onePrice b q)
      (input (CompactRow.keyWire b q++tail) save rev count r)
      (input tail ((CompactRow.keyWire b q).reverse++save)
        ((true::AddressScan.encodeDegree b q).reverse++rev) (false::count) (some false)) := by
  let qword:=AddressPair.degreeSingle b q
  let saved:=(CompactRow.keyWire b q).reverse++save
  let start:=input (CompactRow.keyWire b q++tail) save rev count r
  have hp:=CompactRecord.record_run qword [] tail save r
  have hr : Related readLayout Phase.read readFinish
      (CompactRecord.cfg .next r (CompactRecord.record qword []++tail) save [] []) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (start.stk (readSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish CompactRecord.machine machine (fun _=>rfl) hp hr
  have heq : s=owners tail saved qword [] rev [] count := by
    funext k
    cases k with
    | keys=>exact readGet hsv .source
    | saved=>exact readGet hsv .save
    | word=>exact readGet hsv .first
    | dummy=>exact readGet hsv .second
    | rev | table | count=>apply hsf;intro j;cases j <;> decide
  subst s
  have hf:=KeyFlatten.flatten_record b q rev (some true)
  have hr' : Related flatLayout Phase.flatten (fun _=>.count)
      (KeyFlatten.cfg .start (some true) qword rev)
      (cfg (.flatten .start) (some true) tail saved qword [] rev [] count) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners tail saved qword [] rev [] count) (flatSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next flatLayout Phase.flatten (fun _=>.count) KeyFlatten.machine machine (fun _=>rfl) hf hr'
  let rev':=(true::AddressScan.encodeDegree b q).reverse++rev
  have heq' : t=owners tail saved [] [] rev' [] count := by
    funext k
    cases k with
    | word=>exact flatGet htv .word
    | rev=>exact flatGet htv .rev
    | keys | saved | dummy | table | count=>apply htf;intro j;cases j <;> decide
  subst t
  have hc:=ticks_one (countStep tail saved rev' count (some false))
  have hs' : Ticks (TM2.step machine) (2*qword.length+4) start
    (cfg (.flatten .start) (some true) tail saved qword [] rev [] count):=by
      simpa [readFinish,cfg] using hs
  exact ticks_join (ticks_join hs' ht) hc

set_option linter.unusedSimpArgs false in
private theorem emitStep (x : Bool) (keys rev table count : List Bool) (r : Reg) :
    TM2.step machine (cfg .emit r keys [] [] [] (x::rev) table count)=
      some (cfg .emit (some x) keys [] [] [] rev (x::table) count) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

private theorem emitRun (keys rev table count : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) rev.length (cfg .emit r keys [] [] [] rev table count)
      (cfg .emit z keys [] [] [] [] (rev.reverse++table) count) := by
  induction rev generalizing table r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::table) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (emitStep x keys xs table count r) hz⟩

def rawTable (b : ℕ) (qs : List Degree) : List Bool :=
  AddressScan.records (qs.map (AddressScan.encodeDegree b))

def keyPrice (b : ℕ) (qs : List Degree) : ℕ := (qs.map (onePrice b)).sum+(CompactRow.keysWire b qs).length+(rawTable b qs).length+7

theorem scan_keys (b : ℕ) (qs : List Degree) (save rev count : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (keyPrice b qs+save.length+rev.length)
      (input (CompactRow.keysWire b qs) save rev count r)
      (output (save.reverse++CompactRow.keysWire b qs) (rev.reverse++rawTable b qs)
        (List.replicate qs.length false++count)) := by
  induction qs generalizing save rev count r with
  | nil=>
    let start:=input [false] save rev count r
    have hp:=CompactRecord.record_end [] save r
    have hr : Related readLayout Phase.read readFinish (CompactRecord.cfg .next r [false] save [] []) start := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change (start.stk (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish CompactRecord.machine machine (fun _=>rfl) hp hr
    have heq : s=owners [] (false::save) [] [] rev [] count := by
      funext k
      cases k with
      | keys=>exact readGet hsv .source
      | saved=>exact readGet hsv .save
      | word=>exact readGet hsv .first
      | dummy=>exact readGet hsv .second
      | rev | table | count=>apply hsf;intro j;cases j <;> decide
    subst s
    have hrest:=CompactRecord.restore_all [] (false::save) [] [] (some false)
    have hrel : Related readLayout Phase.restore (fun _=>.sentinel)
        (CompactRecord.cfg .restore (some false) [] (false::save) [] [])
        (cfg (.restore .restore) (some false) [] (false::save) [] [] rev [] count) := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change ((owners [] (false::save) [] [] rev [] count) (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨t,ht,htv,htf⟩:=halt_to_next readLayout Phase.restore (fun _=>.sentinel)
      CompactRecord.machine machine (fun _=>rfl) hrest hrel
    let keys:=save.reverse++[false]
    have heq' : t=owners keys [] [] [] rev [] count := by
      funext k
      cases k with
      | keys=>
        change t .keys=keys
        have hh:=readGet htv .source
        change t .keys=(false::save).reverse++[] at hh
        simpa [keys,List.reverse_cons,List.append_assoc] using hh
      | saved=>exact readGet htv .save
      | word=>exact readGet htv .first
      | dummy=>exact readGet htv .second
      | rev | table | count=>apply htf;intro j;cases j <;> decide
    subst t
    have h₁ : TM2.step machine (cfg .sentinel none keys [] [] [] rev [] count)=
      some (cfg .emit none keys [] [] [] (false::rev) [] count) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go];funext k;cases k <;> rfl
    obtain ⟨z,h₂⟩:=emitRun keys (false::rev) [] count none
    simp only [List.append_nil] at h₂
    have h₃ : TM2.step machine (cfg .emit z keys [] [] [] [] (false::rev).reverse count)=
        some (cfg .done none keys [] [] [] [] (false::rev).reverse count) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
    have h₄ : TM2.step machine (cfg .done none keys [] [] [] [] (false::rev).reverse count)=
        some (output keys (false::rev).reverse count):=rfl
    have hs' : Ticks (TM2.step machine) 2 start (cfg (.restore .restore) (some false) [] (false::save) [] [] rev [] count):=by
      simpa [readFinish,cfg] using hs
    have hfin:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hs' ht) (ticks_one h₁)) h₂) (ticks_one h₃)) (ticks_one h₄)
    simp only [keyPrice,rawTable,CompactRow.keysWire,AddressScan.records,List.map_nil,List.sum_nil,List.flatMap_nil,
      List.nil_append,List.length_singleton,List.length_nil,zero_add,List.replicate_zero]
    convert hfin using 1
    · simp;omega
    · simp [keys,List.reverse_cons]
  | cons q qs ih=>
    have hs : CompactRow.keysWire b (q::qs)=CompactRow.keyWire b q++CompactRow.keysWire b qs := by
      simp [CompactRow.keysWire,List.append_assoc]
    have hraw : rawTable b (q::qs)=true::AddressScan.encodeDegree b q++rawTable b qs:=by
      simp [rawTable,AddressScan.records,List.append_assoc]
    have h₁:=one_key b q (CompactRow.keysWire b qs) save rev count r
    have h₂:=ih ((CompactRow.keyWire b q).reverse++save) ((true::AddressScan.encodeDegree b q).reverse++rev) (false::count) (some false)
    have ht:=ticks_join h₁ h₂
    simp only [List.reverse_append,List.reverse_reverse,List.length_append,List.length_reverse] at ht
    unfold keyPrice at ht ⊢
    rw [hs,hraw]
    simp only [List.map_cons,List.sum_cons,List.length_append,List.length_cons]
    have htime : onePrice b q+((List.map (onePrice b) qs).sum+(CompactRow.keysWire b qs).length+
        (rawTable b qs).length+7+((CompactRow.keyWire b q).length+save.length)+
        ((true::AddressScan.encodeDegree b q).length+rev.length)) =
        (onePrice b q+(List.map (onePrice b) qs).sum)+((CompactRow.keyWire b q).length+(CompactRow.keysWire b qs).length)+
        (true::AddressScan.encodeDegree b q++rawTable b qs).length+7+save.length+rev.length := by
      simp;omega
    rw [htime] at ht
    simpa [List.append_assoc,List.replicate_succ',List.reverse_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem encoded_keys (b : ℕ) (qs : List Degree) :
    Ticks (TM2.step machine) (keyPrice b qs)
      (input (CompactRow.keysWire b qs) [] [] [] none)
      (output (CompactRow.keysWire b qs) (rawTable b qs) (List.replicate qs.length false)) := by
  simpa using scan_keys b qs [] [] [] none

theorem rawTable_source (b : ℕ) (caps : Degree) :
    rawTable b (degrees caps)=AddressScan.records (AddressScan.degreeWords b (baseTable caps)) := by
  simp [rawTable,AddressScan.degreeWords,baseTable,List.map_map,Function.comp_def]

theorem encoded_canonical_keys (b : ℕ) (caps : Degree) :
    Ticks (TM2.step machine) (keyPrice b (degrees caps))
      (input (CompactRow.keysWire b (degrees caps)) [] [] [] none)
      (output (CompactRow.keysWire b (degrees caps))
        (AddressScan.records (AddressScan.degreeWords b (baseTable caps))) (List.replicate (degrees caps).length false)) := by
  simpa [rawTable_source] using encoded_keys b (degrees caps)

end SharpSparseBases.Algorithm.Binary.CompactKeyTable
