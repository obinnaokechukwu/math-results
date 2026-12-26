module
public import SharpSparseBases.AlgorithmMachineCompactEntry
public import SharpSparseBases.AlgorithmMachineAddressSource

/-! Compact row producer. Each key record is consumed once, framed
factor is restored by the compact entry controller, and actual delimiter
commands are pushed. Key table is physically restored for the next
factor. No expanded query/monomial pairing is supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactRow
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | entry (k : CompactEntry.Bank) | keys | saved | dummy deriving DecidableEq, Repr, Fintype
inductive Phase
  | read (p : CompactRecord.Phase) | prep | entry (p : CompactEntry.Phase) | post | drainQ
  | restore (p : CompactRecord.Phase) | finishRow | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def qBank : Bank := .entry (.term (.pair .q))
def streamBank : Bank := .entry (.term .stream)
def readSlot : CompactRecord.Bank→Bank
  | .source=>.keys | .save=>.saved | .first=>qBank | .second=>.dummy
def readLayout : Layout CompactRecord.Alphabet Alphabet :=
  ⟨⟨readSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def entryLayout : Layout CompactEntry.Alphabet Alphabet :=
  ⟨⟨Bank.entry,fun _ _ h=>Bank.entry.inj h⟩,fun _=>Equiv.refl Bool⟩
def readFinish (r : Reg) : Phase := if r=some true then .prep else .restore .restore
def go (p : Phase) : Stmt := .goto fun _=>p
def push (b : Bool) (p : Stmt) : Stmt := .push streamBank (fun _=>b) p
def machine : Phase→Stmt
  | .read p=>relocate readLayout Phase.read readFinish (CompactRecord.machine p)
  | .entry p=>relocate entryLayout Phase.entry (fun _=>.post) (CompactEntry.machine p)
  | .restore p=>relocate readLayout Phase.restore (fun _=>.finishRow) (CompactRecord.machine p)
  | .prep=>push true (push true (push false (push false (go (.entry (.read .next))))))
  | .post=>push true (push false (push true (push false (go .drainQ))))
  | .drainQ=>.pop qBank (fun _ x=>x) (.goto fun r=>if r.isSome then .drainQ else .read .next)
  | .finishRow=>push false (push true (push false (go .done)))
  | .done=>.halt

def owners (q factor keys save template stream : List Bool) : Bank→List Bool
  | .entry k=>CompactEntry.owners q [] [] [] stream factor [] template [] k
  | .keys=>keys | .saved=>save | .dummy=>[]

def cfg (p : Phase) (r : Reg) (q factor keys save template stream : List Bool) : Cfg :=
  ⟨some p,r,owners q factor keys save template stream⟩

def keyWire (b : ℕ) (q : Degree) : List Bool := CompactRecord.record (AddressPair.degreeSingle b q) []
def keysWire (b : ℕ) (qs : List Degree) : List Bool := qs.flatMap (keyWire b)++[false]

def input (b w : ℕ) (f : Factor) (keys save out : List Bool) (r : Reg) : Cfg :=
  cfg (.read .next) r [] (CompactEntry.factorWire b w f) keys save (List.replicate w false) out

def output (b w : ℕ) (f : Factor) (keys out : List Bool) : Cfg :=
  ⟨none,none,owners [] (CompactEntry.factorWire b w f) keys [] (List.replicate w false) out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | read p | restore p=>rw [machine,relocate_calls];exact (CompactRecord.stack_calls p).trans (by decide)
  | entry p=>rw [machine,relocate_calls];exact (CompactEntry.stack_calls p).trans (by decide)
  | prep | post | drainQ | finishRow | done=>decide

private theorem readGet {s : Bank→List Bool} {t : CompactRecord.Bank→List Bool}
    (h : project readLayout s=t) (k : CompactRecord.Bank) : s (readSlot k)=t k := by
  have hh:=congrFun h k;change (s (readSlot k)).map id=t k at hh;simpa using hh
private theorem entryGet {s : Bank→List Bool} {t : CompactEntry.Bank→List Bool}
    (h : project entryLayout s=t) (k : CompactEntry.Bank) : s (.entry k)=t k := by
  have hh:=congrFun h k;change (s (.entry k)).map id=t k at hh;simpa using hh
private theorem read_frame {s t : Bank→List Bool} (h : ∀ j, (∀ k, j≠readLayout.slot k)→t j=s j)
    (j : Bank) (h1 : j≠.keys) (h2 : j≠.saved) (h3 : j≠qBank) (h4 : j≠.dummy) :
    t j=s j := by apply h;intro k;cases k <;> assumption

set_option linter.unusedSimpArgs false in
private theorem prepStep (q factor keys save template stream : List Bool) (r : Reg) :
    TM2.step machine (cfg .prep r q factor keys save template stream)=
      some (cfg (.entry (.read .next)) r q factor keys save template (false::false::true::true::stream)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,push,go,streamBank,CompactEntry.owners,CompactTerm.owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> first | rfl | (rename_i h;cases h <;> rfl)))

set_option linter.unusedSimpArgs false in
private theorem postStep (q factor keys save template stream : List Bool) (r : Reg) :
    TM2.step machine (cfg .post r q factor keys save template stream)=
      some (cfg .drainQ r q factor keys save template (false::true::false::true::stream)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,push,go,streamBank,CompactEntry.owners,CompactTerm.owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> first | rfl | (rename_i h;cases h <;> rfl)))

set_option linter.unusedSimpArgs false in
private theorem drainStep (x : Bool) (q factor keys save template stream : List Bool) (r : Reg) :
    TM2.step machine (cfg .drainQ r (x::q) factor keys save template stream)=
      some (cfg .drainQ (some x) q factor keys save template stream) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,qBank,CompactEntry.owners,CompactTerm.owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> first | rfl | (rename_i h;cases h <;> rfl)))

theorem drain_run (q factor keys save template stream : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (q.length+1) (cfg .drainQ r q factor keys save template stream)
      (cfg (.read .next) none [] factor keys save template stream) := by
  induction q generalizing r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,qBank,CompactEntry.owners,CompactTerm.owners]
  | cons x xs ih=>simpa using Ticks.cons (drainStep x xs factor keys save template stream r) (ih (some x))

def queryChunk (b w : ℕ) (f : Factor) (q : Degree) : List Bool :=
  ([AddressAction.Action.marker false,.entry q f,.marker true]).flatMap (AddressAction.actionWire b w)

def onePrice (b w : ℕ) (f : Factor) (q : Degree) : ℕ :=
  2*(AddressPair.degreeSingle b q).length+4+1+
    (f.length*CompactEntry.onePrice b w q.length+(CompactEntry.factorWire b w f).length+5)+1+
    (AddressPair.degreeSingle b q).length+1

theorem one_query (b w : ℕ) (f : Factor) (q : Degree) (tail save out : List Bool) (r : Reg)
    (h : ∀ m∈f,m.1.length=q.length) :
    Ticks (TM2.step machine) (onePrice b w f q)
      (input b w f (keyWire b q++tail) save out r)
      (input b w f tail ((keyWire b q).reverse++save) (queryChunk b w f q++out) none) := by
  let qword:=AddressPair.degreeSingle b q
  let fac:=CompactEntry.factorWire b w f
  let template:=List.replicate w false
  let saved:=(keyWire b q).reverse++save
  let start:=input b w f (keyWire b q++tail) save out r
  have hp:=CompactRecord.record_run qword [] tail save r
  have hr : Related readLayout Phase.read readFinish
      (CompactRecord.cfg .next r (CompactRecord.record qword []++tail) save [] []) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (start.stk (readSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish CompactRecord.machine machine (fun _=>rfl) hp hr
  have heq : s=owners qword fac tail saved template out := by
    funext k
    cases k with
    | keys=>exact readGet hsv .source
    | saved=>exact readGet hsv .save
    | dummy=>exact readGet hsv .second
    | entry j=>cases j with
      | term k=>cases k with
        | pair p=>cases p with
          | q=>exact readGet hsv .first
          | e | sq | se | rev=>apply read_frame hsf <;> decide
        | width | coeff | temp | stream=>apply read_frame hsf <;> decide
      | source | save | template | copyWork=>apply read_frame hsf <;> decide
  subst s
  have hp₁:=ticks_one (prepStep qword fac tail saved template out (some true))
  have he:=CompactEntry.encoded_entry b w q f (false::true::true::out) (some true) h
  have hrel' : Related entryLayout Phase.entry (fun _=>.post)
      (CompactEntry.input b w q fac [] (false::false::true::true::out) (some true))
      (cfg (.entry (.read .next)) (some true) qword fac tail saved template (false::false::true::true::out)) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners qword fac tail saved template (false::false::true::true::out)) (.entry k)).map id=_
    rw [List.map_id];rfl
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next entryLayout Phase.entry (fun _=>.post) CompactEntry.machine machine (fun _=>rfl) he hrel'
  let rawOut:=AddressQueueLoop.rawQueue b w q f.reverse++false::true::true::out
  have heq' : t=owners qword fac tail saved template rawOut := by
    funext k
    cases k with
    | entry j=>exact entryGet htv j
    | keys | saved | dummy=>apply htf;intro k;cases k <;> decide +revert
  subst t
  have hpost:=ticks_one (postStep qword fac tail saved template rawOut none)
  have hdr:=drain_run qword fac tail saved template (false::true::false::true::rawOut) none
  have hs' : Ticks (TM2.step machine) (2*qword.length+4) start (cfg .prep (some true) qword fac tail saved template out) := by
    simpa [readFinish,cfg] using hs
  have hfin:=ticks_join (ticks_join (ticks_join (ticks_join hs' hp₁) ht) hpost) hdr
  change Ticks (TM2.step machine) _ start (input b w f tail saved (queryChunk b w f q++out) none)
  simpa [onePrice,qword,fac,saved,rawOut,queryChunk,AddressAction.actionWire,List.append_assoc,input,cfg,template,Nat.add_assoc] using hfin


def emitQueries (b w : ℕ) (f : Factor) : List Degree→List Bool→List Bool
  | [],out=>out
  | q::qs,out=>emitQueries b w f qs (queryChunk b w f q++out)

def rowPrice (b w : ℕ) (f : Factor) (qs : List Degree) : ℕ :=
  (qs.map (onePrice b w f)).sum+(keysWire b qs).length+6

set_option linter.unusedSimpArgs false in
private theorem finishRowStep (factor keys template stream : List Bool) (r : Reg) :
    TM2.step machine (cfg .finishRow r [] factor keys [] template stream)=
      some (cfg .done r [] factor keys [] template (false::true::false::stream)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,push,go,streamBank,CompactEntry.owners,CompactTerm.owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> first | rfl | (rename_i h;cases h <;> rfl)))

theorem scan_row (b w : ℕ) (f : Factor) (qs : List Degree) (save out : List Bool) (r : Reg)
    (h : ∀ q∈qs,∀ m∈f,m.1.length=q.length) :
    Ticks (TM2.step machine) (rowPrice b w f qs+save.length)
      (input b w f (keysWire b qs) save out r)
      (output b w f (save.reverse++keysWire b qs) (false::true::false::emitQueries b w f qs out)) := by
  induction qs generalizing out save r with
  | nil=>
    let fac:=CompactEntry.factorWire b w f
    let template:=List.replicate w false
    let start:=input b w f [false] save out r
    have hp:=CompactRecord.record_end [] save r
    have hr : Related readLayout Phase.read readFinish (CompactRecord.cfg .next r [false] save [] []) start := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change (start.stk (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish CompactRecord.machine machine
      (fun _=>rfl) hp hr
    have heq : s=owners [] fac [] (false::save) template out := by
      funext k
      cases k with
      | keys=>exact readGet hsv .source
      | saved=>exact readGet hsv .save
      | dummy=>exact readGet hsv .second
      | entry j=>cases j with
        | term k=>cases k with
          | pair p=>cases p with
            | q=>exact readGet hsv .first
            | e | sq | se | rev=>apply read_frame hsf <;> decide
          | width | coeff | temp | stream=>apply read_frame hsf <;> decide
        | source | save | template | copyWork=>apply read_frame hsf <;> decide
    subst s
    have hrest:=CompactRecord.restore_all [] (false::save) [] [] (some false)
    have hrel : Related readLayout Phase.restore (fun _=>.finishRow)
        (CompactRecord.cfg .restore (some false) [] (false::save) [] [])
        ⟨some (.restore .restore),some false,owners [] fac [] (false::save) template out⟩ := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change ((owners [] fac [] (false::save) template out) (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨t,ht,htv,htf⟩:=halt_to_next readLayout Phase.restore (fun _=>.finishRow)
      CompactRecord.machine machine (fun _=>rfl) hrest hrel
    have heq' : t=owners [] fac (save.reverse++[false]) [] template out := by
      funext k
      cases k with
      | keys=>
        change t .keys=save.reverse++[false]
        have hh:=readGet htv .source
        change t .keys=(false::save).reverse++[] at hh
        simpa [List.reverse_cons,List.append_assoc] using hh
      | saved=>exact readGet htv .save
      | dummy=>exact readGet htv .second
      | entry j=>cases j with
        | term k=>cases k with
          | pair p=>cases p with
            | q=>exact readGet htv .first
            | e | sq | se | rev=>apply read_frame htf <;> decide
          | width | coeff | temp | stream=>apply read_frame htf <;> decide
        | source | save | template | copyWork=>apply read_frame htf <;> decide
    subst t
    have hfin₁:=ticks_one (finishRowStep fac (save.reverse++[false]) template out none)
    have hlast : TM2.step machine
      (cfg .done none [] fac (save.reverse++[false]) [] template (false::true::false::out))=
        some (output b w f (save.reverse++[false]) (false::true::false::out)):=rfl
    have hs' : Ticks (TM2.step machine) 2 start
      ⟨some (.restore .restore),some false,owners [] fac [] (false::save) template out⟩:=by
      simpa [readFinish,cfg] using hs
    have hfin:=ticks_join (ticks_join (ticks_join hs' ht) hfin₁) (ticks_one hlast)
    simp only [rowPrice,keysWire,emitQueries,List.map_nil,List.sum_nil,List.flatMap_nil,List.nil_append,List.length_singleton,zero_add]
    convert hfin using 1
    simp;omega
  | cons q qs ih=>
    have hs : keysWire b (q::qs)=keyWire b q++keysWire b qs := by simp [keysWire,List.append_assoc]
    have h₁:=one_query b w f q (keysWire b qs) save out r (h q (by simp))
    have h₂:=ih ((keyWire b q).reverse++save) (queryChunk b w f q++out) none
      (fun x hx=>h x (by simp [hx]))
    have ht:=ticks_join h₁ h₂
    simp only [List.reverse_append,List.reverse_reverse,List.length_append,List.length_reverse] at ht
    unfold rowPrice at ht ⊢
    rw [hs]
    simp only [List.map_cons,List.sum_cons,List.length_append]
    have htime : onePrice b w f q + ((List.map (onePrice b w f) qs).sum + (keysWire b qs).length + 6 + ((keyWire b q).length+save.length)) =
      (onePrice b w f q+(List.map (onePrice b w f) qs).sum) + ((keyWire b q).length+(keysWire b qs).length)+6+save.length := by omega
    rw [htime] at ht
    simpa [emitQueries,List.append_assoc] using ht

theorem emitQueries_reverse (b w : ℕ) (f : Factor) (qs : List Degree) (out : List Bool) :
    emitQueries b w f qs out=qs.reverse.flatMap (queryChunk b w f)++out := by
  induction qs generalizing out with
  | nil=>rfl
  | cons q qs ih=>simp [emitQueries,List.reverse_cons,List.flatMap_append,ih,List.append_assoc]

theorem encoded_row (b w : ℕ) (f : Factor) (qs : List Degree) (out : List Bool) (r : Reg)
    (h : ∀ q∈qs,∀ m∈f,m.1.length=q.length) :
    Ticks (TM2.step machine) (rowPrice b w f qs)
      (input b w f (keysWire b qs) [] out r)
      (output b w f (keysWire b qs) ((AddressAction.rowActions f qs).flatMap (AddressAction.actionWire b w)++out)) := by
  have ht:=scan_row b w f qs [] out r h
  rw [emitQueries_reverse] at ht
  have hh : (AddressAction.rowQueries f qs).flatMap (AddressAction.actionWire b w)=
      qs.reverse.flatMap (queryChunk b w f) := by
    unfold AddressAction.rowQueries
    generalize qs.reverse=xs
    induction xs with
    | nil=>rfl
    | cons q qs ih=>simp [queryChunk,ih]
  simpa [AddressAction.rowActions,hh,AddressAction.actionWire,List.append_assoc] using ht

end SharpSparseBases.Algorithm.Binary.CompactRow
