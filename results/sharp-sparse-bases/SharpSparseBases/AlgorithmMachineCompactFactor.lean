module
public import SharpSparseBases.AlgorithmMachineCompactRow

/-! Compact source factor-list producer for all address action records.
One stored factor and the original key table are reused physically,
without an expanded input job list. Factors are read in reverse source
order because output commands are prepended. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactFactor
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | row (k : CompactRow.Bank) | factors | saved | dummy deriving DecidableEq, Repr, Fintype
inductive Phase
  | read (p : CompactRecord.Phase) | prep | row (p : CompactRow.Phase) | drainF
  | restore (p : CompactRecord.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def factorBank : Bank := .row (.entry .source)
def streamBank : Bank := .row CompactRow.streamBank
def readSlot : CompactRecord.Bank→Bank
  | .source=>.factors | .save=>.saved | .first=>factorBank | .second=>.dummy
def readLayout : Layout CompactRecord.Alphabet Alphabet :=
  ⟨⟨readSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def rowLayout : Layout CompactRow.Alphabet Alphabet :=
  ⟨⟨Bank.row,fun _ _ h=>Bank.row.inj h⟩,fun _=>Equiv.refl Bool⟩
def readFinish (r : Reg) : Phase := if r=some true then .prep else .restore .restore
def go (p : Phase) : Stmt := .goto fun _=>p
def push (b : Bool) (p : Stmt) : Stmt := .push streamBank (fun _=>b) p
def machine : Phase→Stmt
  | .read p=>relocate readLayout Phase.read readFinish (CompactRecord.machine p)
  | .row p=>relocate rowLayout Phase.row (fun _=>.drainF) (CompactRow.machine p)
  | .restore p=>relocate readLayout Phase.restore (fun _=>.done) (CompactRecord.machine p)
  | .prep=>push true (push true (push false (go (.row (.read .next)))))
  | .drainF=>.pop factorBank (fun _ x=>x) (.goto fun r=>if r.isSome then .drainF else .read .next)
  | .done=>.halt

def owners (factor keys template stream factors saved : List Bool) : Bank→List Bool
  | .row k=>CompactRow.owners [] factor keys [] template stream k
  | .factors=>factors | .saved=>saved | .dummy=>[]

def cfg (p : Phase) (r : Reg) (factor keys template stream factors saved : List Bool) : Cfg :=
  ⟨some p,r,owners factor keys template stream factors saved⟩

def factorRecord (b w : ℕ) (f : Factor) : List Bool := CompactRecord.record (CompactEntry.factorWire b w f) []
def factorsWire (b w : ℕ) (fs : List Factor) : List Bool := fs.flatMap (factorRecord b w)++[false]

def input (b w : ℕ) (qs : List Degree) (factors saved out : List Bool) (r : Reg) : Cfg :=
  cfg (.read .next) r [] (CompactRow.keysWire b qs) (List.replicate w false) out factors saved

def output (b w : ℕ) (qs : List Degree) (factors out : List Bool) : Cfg :=
  ⟨none,none,owners [] (CompactRow.keysWire b qs) (List.replicate w false) out factors []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | read p | restore p=>rw [machine,relocate_calls];exact (CompactRecord.stack_calls p).trans (by decide)
  | row p=>rw [machine,relocate_calls];exact CompactRow.stack_calls p
  | prep | drainF | done=>decide

private theorem readGet {s : Bank→List Bool} {t : CompactRecord.Bank→List Bool}
    (h : project readLayout s=t) (k : CompactRecord.Bank) : s (readSlot k)=t k := by
  have hh:=congrFun h k;change (s (readSlot k)).map id=t k at hh;simpa using hh
private theorem rowGet {s : Bank→List Bool} {t : CompactRow.Bank→List Bool}
    (h : project rowLayout s=t) (k : CompactRow.Bank) : s (.row k)=t k := by
  have hh:=congrFun h k;change (s (.row k)).map id=t k at hh;simpa using hh
private theorem read_frame {s t : Bank→List Bool} (h : ∀ j, (∀ k, j≠readLayout.slot k)→t j=s j)
    (j : Bank) (h1 : j≠.factors) (h2 : j≠.saved) (h3 : j≠factorBank) (h4 : j≠.dummy) :
    t j=s j := by apply h;intro k;cases k <;> assumption

set_option linter.unusedSimpArgs false in
private theorem prepStep (factor keys template stream factors saved : List Bool) (r : Reg) :
    TM2.step machine (cfg .prep r factor keys template stream factors saved)=
      some (cfg (.row (.read .next)) r factor keys template (false::true::true::stream) factors saved) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,push,go,streamBank,CompactRow.streamBank,CompactRow.owners,CompactEntry.owners,CompactTerm.owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> first | rfl | (rename_i h;cases h <;> first | rfl | (rename_i i;cases i <;> rfl))))

set_option linter.unusedSimpArgs false in
private theorem drainStep (x : Bool) (factor keys template stream factors saved : List Bool) (r : Reg) :
    TM2.step machine (cfg .drainF r (x::factor) keys template stream factors saved)=
      some (cfg .drainF (some x) factor keys template stream factors saved) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,factorBank,CompactRow.owners,CompactEntry.owners,CompactTerm.owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))

theorem drain_run (factor keys template stream factors saved : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (factor.length+1) (cfg .drainF r factor keys template stream factors saved)
      (cfg (.read .next) none [] keys template stream factors saved) := by
  induction factor generalizing r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,factorBank,CompactRow.owners,CompactEntry.owners]
  | cons x xs ih=>simpa using Ticks.cons (drainStep x xs keys template stream factors saved r) (ih (some x))

def factorChunk (b w : ℕ) (qs : List Degree) (f : Factor) : List Bool :=
  (AddressAction.rowActions f qs++[AddressAction.Action.marker true]).flatMap (AddressAction.actionWire b w)

def onePrice (b w : ℕ) (qs : List Degree) (f : Factor) : ℕ :=
  2*(CompactEntry.factorWire b w f).length+4+1+CompactRow.rowPrice b w f qs+
    (CompactEntry.factorWire b w f).length+1

theorem one_factor (b w : ℕ) (qs : List Degree) (f : Factor) (tail save out : List Bool) (r : Reg)
    (h : ∀ q∈qs,∀ m∈f,m.1.length=q.length) :
    Ticks (TM2.step machine) (onePrice b w qs f)
      (input b w qs (factorRecord b w f++tail) save out r)
      (input b w qs tail ((factorRecord b w f).reverse++save) (factorChunk b w qs f++out) none) := by
  let fac:=CompactEntry.factorWire b w f
  let keys:=CompactRow.keysWire b qs
  let template:=List.replicate w false
  let saved:=(factorRecord b w f).reverse++save
  let start:=input b w qs (factorRecord b w f++tail) save out r
  have hp:=CompactRecord.record_run fac [] tail save r
  have hr : Related readLayout Phase.read readFinish
      (CompactRecord.cfg .next r (CompactRecord.record fac []++tail) save [] []) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (start.stk (readSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish CompactRecord.machine machine (fun _=>rfl) hp hr
  have heq : s=owners fac keys template out tail saved := by
    funext k
    cases k with
    | factors=>exact readGet hsv .source
    | saved=>exact readGet hsv .save
    | dummy=>exact readGet hsv .second
    | row j=>cases j with
      | entry k=>cases k with
        | source=>exact readGet hsv .first
        | term p=>apply read_frame hsf <;> decide +revert
        | save | template | copyWork=>apply read_frame hsf <;> decide
      | keys | saved | dummy=>apply read_frame hsf <;> decide
  subst s
  have hp₁:=ticks_one (prepStep fac keys template out tail saved (some true))
  have hrow:=CompactRow.encoded_row b w f qs (false::true::true::out) (some true) h
  have hrel' : Related rowLayout Phase.row (fun _=>.drainF)
      (CompactRow.input b w f keys [] (false::true::true::out) (some true))
      (cfg (.row (.read .next)) (some true) fac keys template (false::true::true::out) tail saved) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners fac keys template (false::true::true::out) tail saved) (.row k)).map id=_
    rw [List.map_id];rfl
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next rowLayout Phase.row (fun _=>.drainF) CompactRow.machine machine (fun _=>rfl) hrow hrel'
  let rawOut:=(AddressAction.rowActions f qs).flatMap (AddressAction.actionWire b w)++false::true::true::out
  have heq' : t=owners fac keys template rawOut tail saved := by
    funext k
    cases k with
    | row j=>exact rowGet htv j
    | factors | saved | dummy=>apply htf;intro k;cases k <;> decide +revert
  subst t
  have hdr:=drain_run fac keys template rawOut tail saved none
  have hs' : Ticks (TM2.step machine) (2*fac.length+4) start (cfg .prep (some true) fac keys template out tail saved) := by
    simpa [readFinish,cfg] using hs
  have hfin:=ticks_join (ticks_join (ticks_join hs' hp₁) ht) hdr
  change Ticks (TM2.step machine) _ start (input b w qs tail saved (factorChunk b w qs f++out) none)
  simpa [onePrice,fac,saved,rawOut,factorChunk,AddressAction.actionWire,List.flatMap_append,List.append_assoc,
    input,cfg,template,keys,Nat.add_assoc] using hfin

def emitFactors (b w : ℕ) (qs : List Degree) : List Factor→List Bool→List Bool
  | [],out=>out
  | f::fs,out=>emitFactors b w qs fs (factorChunk b w qs f++out)

def scanPrice (b w : ℕ) (qs : List Degree) (fs : List Factor) (saveLen : ℕ) : ℕ :=
  (fs.map (onePrice b w qs)).sum+(factorsWire b w fs).length+saveLen+5

theorem scan_factors (b w : ℕ) (qs : List Degree) (fs : List Factor) (save out : List Bool) (r : Reg)
    (h : ∀ f∈fs,∀ q∈qs,∀ m∈f,m.1.length=q.length) :
    Ticks (TM2.step machine) (scanPrice b w qs fs save.length)
      (input b w qs (factorsWire b w fs) save out r)
      (output b w qs (save.reverse++factorsWire b w fs) (emitFactors b w qs fs out)) := by
  induction fs generalizing out save r with
  | nil=>
    let keys:=CompactRow.keysWire b qs
    let template:=List.replicate w false
    let start:=input b w qs [false] save out r
    have hp:=CompactRecord.record_end [] save r
    have hr : Related readLayout Phase.read readFinish (CompactRecord.cfg .next r [false] save [] []) start := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change (start.stk (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish CompactRecord.machine machine
      (fun _=>rfl) hp hr
    have heq : s=owners [] keys template out [] (false::save) := by
      funext k
      cases k with
      | factors=>exact readGet hsv .source
      | saved=>exact readGet hsv .save
      | dummy=>exact readGet hsv .second
      | row j=>cases j with
        | entry k=>cases k with
          | source=>exact readGet hsv .first
          | term p=>apply read_frame hsf <;> decide +revert
          | save | template | copyWork=>apply read_frame hsf <;> decide
        | keys | saved | dummy=>apply read_frame hsf <;> decide
    subst s
    have hrest:=CompactRecord.restore_all [] (false::save) [] [] (some false)
    have hrel : Related readLayout Phase.restore (fun _=>.done)
        (CompactRecord.cfg .restore (some false) [] (false::save) [] [])
        ⟨some (.restore .restore),some false,owners [] keys template out [] (false::save)⟩ := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change ((owners [] keys template out [] (false::save)) (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨t,ht,htv,htf⟩:=halt_to_next readLayout Phase.restore (fun _=>.done) CompactRecord.machine machine
      (fun _=>rfl) hrest hrel
    have heq' : t=owners [] keys template out (save.reverse++[false]) [] := by
      funext k
      cases k with
      | factors=>
        change t .factors=save.reverse++[false]
        have hh:=readGet htv .source
        change t .factors=(false::save).reverse++[] at hh
        simpa [List.reverse_cons,List.append_assoc] using hh
      | saved=>exact readGet htv .save
      | dummy=>exact readGet htv .second
      | row j=>cases j with
        | entry k=>cases k with
          | source=>exact readGet htv .first
          | term p=>apply read_frame htf <;> decide +revert
          | save | template | copyWork=>apply read_frame htf <;> decide
        | keys | saved | dummy=>apply read_frame htf <;> decide
    subst t
    have hlast : TM2.step machine ⟨some .done,none,owners [] keys template out (save.reverse++[false]) []⟩=
        some (output b w qs (save.reverse++[false]) out):=rfl
    have hs':Ticks (TM2.step machine) 2 start
      ⟨some (.restore .restore),some false,owners [] keys template out [] (false::save)⟩:=by
      simpa [readFinish] using hs
    have hfin:=ticks_join (ticks_join hs' ht) (ticks_one hlast)
    simp only [scanPrice,factorsWire,emitFactors,List.map_nil,List.sum_nil,List.flatMap_nil,List.nil_append,List.length_singleton,zero_add]
    convert hfin using 1
    simp;omega
  | cons f fs ih=>
    have hf:=h f (by simp)
    have hs : factorsWire b w (f::fs)=factorRecord b w f++factorsWire b w fs := by
      simp [factorsWire,List.append_assoc]
    have h₁:=one_factor b w qs f (factorsWire b w fs) save out r hf
    have h₂:=ih ((factorRecord b w f).reverse++save) (factorChunk b w qs f++out) none
      (fun x hx=>h x (by simp [hx]))
    have ht:=ticks_join h₁ h₂
    simp only [scanPrice,List.reverse_append,List.reverse_reverse,List.length_append,List.length_reverse] at ht
    rw [hs]
    simpa [hs,scanPrice,emitFactors,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht

theorem emitFactors_reverse (b w : ℕ) (qs : List Degree) (fs : List Factor) (out : List Bool) :
    emitFactors b w qs fs out=fs.reverse.flatMap (factorChunk b w qs)++out := by
  induction fs generalizing out with
  | nil=>rfl
  | cons f fs ih=>simp [emitFactors,List.reverse_cons,List.flatMap_append,ih,List.append_assoc]

theorem factorChunks_wire (b w : ℕ) (caps : Degree) (fs : List Factor) :
    fs.flatMap (factorChunk b w (degrees caps))++[false,false]=
      AddressAction.actionsWire b w (AddressAction.factorActions caps fs) := by
  unfold factorChunk AddressAction.actionsWire AddressAction.factorActions
  rw [List.flatMap_assoc]

private theorem bounded_degree_length {caps q : Degree} (h : BoundedDegree caps q) : q.length=caps.length := by
  induction caps generalizing q with
  | nil=>cases q <;> simp_all [BoundedDegree]
  | cons a as ih=>
    cases q with
    | nil=>simp [BoundedDegree] at h
    | cons c cs=>simp [ih h.2]

/-- Actual compact factor-list and key table reused physically. Output is
the exact raw expanded source action wire, with original compact inputs restored. -/
theorem encoded_factors (b w : ℕ) (caps : Degree) (fs : List Factor) (r : Reg)
    (h : ∀ f∈fs,∀ m∈f,m.1.length=caps.length) :
    Ticks (TM2.step machine) (scanPrice b w (degrees caps) fs.reverse 0)
      (input b w (degrees caps) (factorsWire b w fs.reverse) [] [false,false] r)
      (output b w (degrees caps) (factorsWire b w fs.reverse)
        (AddressAction.actionsWire b w (AddressAction.factorActions caps fs))) := by
  have ht:=scan_factors b w (degrees caps) fs.reverse [] [false,false] r (fun f hf q hq m hm=>
    (h f (by simpa using hf) m hm).trans (bounded_degree_length ((mem_degrees caps q).mp hq)).symm)
  rw [emitFactors_reverse,List.reverse_reverse,factorChunks_wire] at ht
  simpa using ht

end SharpSparseBases.Algorithm.Binary.CompactFactor
