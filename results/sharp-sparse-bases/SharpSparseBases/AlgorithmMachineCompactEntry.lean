module
public import SharpSparseBases.AlgorithmMachineCompactRecord
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineCompactTerm
public import SharpSparseBases.AlgorithmMachineAddressQueueLoop

/-! Compact one-query producer. A whole factor is stored only once;
the cursor reads each raw monomial, copies the physical unary width
template, generates its raw term from independent q/e records, and
drains the retired e word. The compact factor is restored at the end,
ready for the next query. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactEntry
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | term (k : CompactTerm.Bank) | source | save | template | copyWork deriving DecidableEq, Repr, Fintype
inductive Phase
  | read (p : CompactRecord.Phase) | copy (p : CompactCopy.Phase)
  | term (p : CompactTerm.Phase) | drainE | restore (p : CompactRecord.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def readSlot : CompactRecord.Bank→Bank
  | .source=>.source | .save=>.save | .first=>.term (.pair .e) | .second=>.term .coeff
def readLayout : Layout CompactRecord.Alphabet Alphabet :=
  ⟨⟨readSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copySlot : CompactCopy.Bank→Bank
  | .source=>.template | .work=>.copyWork | .out=>.term .width
def copyLayout : Layout CompactCopy.Alphabet Alphabet :=
  ⟨⟨copySlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def termLayout : Layout CompactTerm.Alphabet Alphabet :=
  ⟨⟨Bank.term,fun _ _ h=>Bank.term.inj h⟩,fun _=>Equiv.refl Bool⟩
def readFinish (r : Reg) : Phase := if r=some true then .copy .take else .restore .restore

def machine : Phase→Stmt
  | .read p=>relocate readLayout Phase.read readFinish (CompactRecord.machine p)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.term (.pair .outerQ)) (CompactCopy.machine p)
  | .term p=>relocate termLayout Phase.term (fun _=>.drainE) (CompactTerm.machine p)
  | .restore p=>relocate readLayout Phase.restore (fun _=>.done) (CompactRecord.machine p)
  | .drainE=>.pop (.term (.pair .e)) (fun _ x=>x) (.goto fun r=>if r.isSome then .drainE else .read .next)
  | .done=>.halt

def owners (q e width coeff stream source save template work : List Bool) : Bank→List Bool
  | .term k=>CompactTerm.owners q e width coeff stream k
  | .source=>source | .save=>save | .template=>template | .copyWork=>work

def cfg (p : Phase) (r : Reg) (q e width coeff stream source save template work : List Bool) : Cfg :=
  ⟨some p,r,owners q e width coeff stream source save template work⟩

def monomialWire (b w : ℕ) (m : Monomial) : List Bool :=
  CompactRecord.record (AddressPair.degreeSingle b m.1) (bits w m.2).reverse

def factorWire (b w : ℕ) (f : Factor) : List Bool := f.flatMap (monomialWire b w)++[false]

def input (b w : ℕ) (q : Degree) (source save out : List Bool) (r : Reg) : Cfg :=
  cfg (.read .next) r (AddressPair.degreeSingle b q) [] [] [] out source save (List.replicate w false) []

def output (b w : ℕ) (q : Degree) (source out : List Bool) : Cfg :=
  ⟨none,none,owners (AddressPair.degreeSingle b q) [] [] [] out source [] (List.replicate w false) []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | read p=>rw [machine,relocate_calls];exact CompactRecord.stack_calls p
  | copy p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | term p=>rw [machine,relocate_calls];exact CompactTerm.stack_calls p
  | restore p=>rw [machine,relocate_calls];exact CompactRecord.stack_calls p
  | drainE | done=>decide

private theorem readGet {s : Bank→List Bool} {t : CompactRecord.Bank→List Bool}
    (h : project readLayout s=t) (k : CompactRecord.Bank) : s (readSlot k)=t k := by
  have hh:=congrFun h k;change (s (readSlot k)).map id=t k at hh;simpa using hh
private theorem copyGet {s : Bank→List Bool} {t : CompactCopy.Bank→List Bool}
    (h : project copyLayout s=t) (k : CompactCopy.Bank) : s (copySlot k)=t k := by
  have hh:=congrFun h k;change (s (copySlot k)).map id=t k at hh;simpa using hh
private theorem termGet {s : Bank→List Bool} {t : CompactTerm.Bank→List Bool}
    (h : project termLayout s=t) (k : CompactTerm.Bank) : s (.term k)=t k := by
  have hh:=congrFun h k;change (s (.term k)).map id=t k at hh;simpa using hh

private theorem read_frame {s t : Bank→List Bool} (h : ∀ j, (∀ k, j≠readLayout.slot k)→t j=s j)
    (j : Bank) (h1 : j≠.source) (h2 : j≠.save) (h3 : j≠.term (.pair .e)) (h4 : j≠.term .coeff) :
    t j=s j := by apply h;intro k;cases k <;> assumption
private theorem copy_frame {s t : Bank→List Bool} (h : ∀ j, (∀ k, j≠copyLayout.slot k)→t j=s j)
    (j : Bank) (h1 : j≠.template) (h2 : j≠.copyWork) (h3 : j≠.term .width) :
    t j=s j := by apply h;intro k;cases k <;> assumption

set_option linter.unusedSimpArgs false in
private theorem drainStep (x : Bool) (q e stream source save template : List Bool) (r : Reg) :
    TM2.step machine (cfg .drainE r q (x::e) [] [] stream source save template [])=
      some (cfg .drainE (some x) q e [] [] stream source save template []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,CompactTerm.owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i z;cases z <;> rfl))

theorem drain_run (q e stream source save template : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (e.length+1) (cfg .drainE r q e [] [] stream source save template [])
      (cfg (.read .next) none q [] [] [] stream source save template []) := by
  induction e generalizing r with
  | nil=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,CompactTerm.owners]
  | cons x xs ih=>
    simpa using Ticks.cons (drainStep x q xs stream source save template r) (ih (some x))

def onePrice (b w d : ℕ) : ℕ :=
  2*((2*b+2)*d+1)+2*w+4 + (2*w+3) +
  ((8*b+8)*d+7+(3*((3*b+2)*d+1)+5*w+10)+1) + ((2*b+2)*d+1)+1

theorem one_monomial (b w : ℕ) (q : Degree) (m : Monomial) (tail save out : List Bool) (r : Reg)
    (hl : q.length=m.1.length) :
    Ticks (TM2.step machine) (onePrice b w q.length)
      (input b w q (monomialWire b w m++tail) save out r)
      (input b w q tail ((monomialWire b w m).reverse++save)
        (AddressQueueLoop.rawTerm b w q m++out) none) := by
  let qword:=AddressPair.degreeSingle b q
  let eword:=AddressPair.degreeSingle b m.1
  let coeff:=(bits w m.2).reverse
  let template:=List.replicate w false
  let saved:=(monomialWire b w m).reverse++save
  let start:=input b w q (monomialWire b w m++tail) save out r
  have hp:=CompactRecord.record_run eword coeff tail save r
  have hr : Related readLayout Phase.read readFinish
      (CompactRecord.cfg .next r (CompactRecord.record eword coeff++tail) save [] []) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (start.stk (readSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish
    CompactRecord.machine machine (fun _=>rfl) hp hr
  have heq : s=owners qword eword [] coeff out tail saved template [] := by
    funext k
    cases k with
    | source=>exact readGet hsv .source
    | save=>exact readGet hsv .save
    | template | copyWork=>apply read_frame hsf <;> decide
    | term j=>cases j with
      | coeff=>exact readGet hsv .second
      | pair p=>cases p with
        | e=>exact readGet hsv .first
        | q | sq | se | rev=>apply read_frame hsf <;> decide
      | width | temp | stream=>apply read_frame hsf <;> decide
  subst s
  have hc:=CompactCopy.encoded_copy template [] (some true)
  have hr' : Related copyLayout Phase.copy (fun _=>.term (.pair .outerQ))
      (CompactCopy.cfg .take (some true) template [] [])
      ⟨some (.copy .take),some true,owners qword eword [] coeff out tail saved template []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners qword eword [] coeff out tail saved template []) (copySlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.term (.pair .outerQ))
    CompactCopy.machine machine (fun _=>rfl) hc hr'
  have heq' : t=owners qword eword template coeff out tail saved template [] := by
    funext k
    cases k with
    | source | save=>apply copy_frame htf <;> decide
    | template=>exact copyGet htv .source
    | copyWork=>exact copyGet htv .work
    | term j=>cases j with
      | width=>
        change t (.term .width)=template
        have hh:=copyGet htv .out
        change t (.term .width)=template++[] at hh
        simpa using hh
      | coeff | temp | stream=>apply copy_frame htf <;> decide
      | pair p=>cases p <;> apply copy_frame htf <;> decide
  subst t
  have hterm:=CompactTerm.encoded_compact_term b w q m.1 m.2 out hl
  have hrel : Related termLayout Phase.term (fun _=>.drainE)
      (CompactTerm.input b w q m.1 m.2 out)
      ⟨some (.term (.pair .outerQ)),none,owners qword eword template coeff out tail saved template []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners qword eword template coeff out tail saved template []) (.term k)).map id=_
    rw [List.map_id];rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next termLayout Phase.term (fun _=>.drainE)
    CompactTerm.machine machine (fun _=>rfl) hterm hrel
  let out':=AddressQueueLoop.rawTerm b w q m++out
  have heq'' : u=owners qword eword [] [] out' tail saved template [] := by
    funext k
    cases k with
    | term j=>exact termGet huv j
    | source | save | template | copyWork=>apply huf;intro k;cases k <;> decide +revert
  subst u
  have hlast:=drain_run qword eword out' tail saved template none
  have hs' : Ticks (TM2.step machine) (2*eword.length+2*coeff.length+4) start
      ⟨some (.copy .take),some true,owners qword eword [] coeff out tail saved template []⟩:=by
    simpa [readFinish] using hs
  have hfin:=ticks_join (ticks_join (ticks_join hs' ht) hu) hlast
  dsimp [eword,coeff,template] at hfin
  rw [AddressPair.degreeSingle_length,List.length_reverse,bits_length,List.length_replicate,
    AddressTerm.raw_length b q m.1 hl,←hl] at hfin
  exact hfin


def emitTerms (b w : ℕ) (q : Degree) : Factor→List Bool→List Bool
  | [],out=>out
  | m::ms,out=>emitTerms b w q ms (AddressQueueLoop.rawTerm b w q m++out)

theorem scan_entry (b w : ℕ) (q : Degree) (f : Factor) (save out : List Bool) (r : Reg)
    (h : ∀ m∈f,m.1.length=q.length) :
    Ticks (TM2.step machine) (f.length*onePrice b w q.length+(factorWire b w f).length+save.length+5)
      (input b w q (factorWire b w f) save out r)
      (output b w q (save.reverse++factorWire b w f) (emitTerms b w q f out)) := by
  induction f generalizing out save r with
  | nil=>
    let qword:=AddressPair.degreeSingle b q
    let template:=List.replicate w false
    let start:=input b w q [false] save out r
    have hp:=CompactRecord.record_end [] save r
    have hr : Related readLayout Phase.read readFinish (CompactRecord.cfg .next r [false] save [] []) start := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change (start.stk (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish CompactRecord.machine machine
      (fun _=>rfl) hp hr
    have heq : s=owners qword [] [] [] out [] (false::save) template [] := by
      funext k
      cases k with
      | source=>exact readGet hsv .source
      | save=>exact readGet hsv .save
      | template | copyWork=>apply read_frame hsf <;> decide
      | term j=>cases j with
        | coeff=>exact readGet hsv .second
        | pair p=>cases p with
          | e=>exact readGet hsv .first
          | q | sq | se | rev=>apply read_frame hsf <;> decide
        | width | temp | stream=>apply read_frame hsf <;> decide
    subst s
    have hrest:=CompactRecord.restore_all [] (false::save) [] [] (some false)
    have hrel : Related readLayout Phase.restore (fun _=>.done)
        (CompactRecord.cfg .restore (some false) [] (false::save) [] [])
        ⟨some (.restore .restore),some false,owners qword [] [] [] out [] (false::save) template []⟩ := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change ((owners qword [] [] [] out [] (false::save) template []) (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨t,ht,htv,htf⟩:=halt_to_next readLayout Phase.restore (fun _=>.done)
      CompactRecord.machine machine (fun _=>rfl) hrest hrel
    have heq' : t=owners qword [] [] [] out (save.reverse++[false]) [] template [] := by
      funext k
      cases k with
      | source=>
        change t .source=save.reverse++[false]
        have hh:=readGet htv .source
        change t .source=(false::save).reverse++[] at hh
        simpa [List.reverse_cons,List.append_assoc] using hh
      | save=>exact readGet htv .save
      | template | copyWork=>apply read_frame htf <;> decide
      | term j=>cases j with
        | coeff=>exact readGet htv .second
        | pair p=>cases p with
          | e=>exact readGet htv .first
          | q | sq | se | rev=>apply read_frame htf <;> decide
        | width | temp | stream=>apply read_frame htf <;> decide
    subst t
    have hlast : TM2.step machine
        ⟨some .done,none,owners qword [] [] [] out (save.reverse++[false]) [] template []⟩=
          some (output b w q (save.reverse++[false]) out):=rfl
    have hs':Ticks (TM2.step machine) 2 start
      ⟨some (.restore .restore),some false,owners qword [] [] [] out [] (false::save) template []⟩:=by
      simpa [readFinish] using hs
    have hfin:=ticks_join (ticks_join hs' ht) (ticks_one hlast)
    simp only [factorWire,emitTerms,List.flatMap_nil,List.nil_append,List.length_nil,List.length_singleton,zero_mul,zero_add]
    convert hfin using 1
    simp;omega
  | cons m ms ih=>
    have hm:=h m (by simp)
    have hs : factorWire b w (m::ms)=monomialWire b w m++factorWire b w ms := by
      simp [factorWire,List.append_assoc]
    have h₁:=one_monomial b w q m (factorWire b w ms) save out r hm.symm
    have h₂:=ih ((monomialWire b w m).reverse++save) (AddressQueueLoop.rawTerm b w q m++out) none
      (fun x hx=>h x (by simp [hx]))
    have ht:=ticks_join h₁ h₂
    simp only [List.reverse_append,List.reverse_reverse,List.length_append,List.length_reverse] at ht
    rw [hs]
    simpa [emitTerms,List.append_assoc,Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht

theorem emitTerms_append (b w : ℕ) (q : Degree) (f g : Factor) (out : List Bool) :
    emitTerms b w q (f++g) out=emitTerms b w q g (emitTerms b w q f out) := by
  induction f generalizing out with
  | nil=>rfl
  | cons m ms ih=>exact ih _

theorem emitTerms_reverse (b w : ℕ) (q : Degree) (f : Factor) (out : List Bool) :
    emitTerms b w q f out=f.reverse.flatMap (AddressQueueLoop.rawTerm b w q)++out := by
  induction f generalizing out with
  | nil=>rfl
  | cons m ms ih=>simp [emitTerms,List.reverse_cons,List.flatMap_append,ih,List.append_assoc]

/-- Full compact factor read once per query. Source key and factor
remain at their original physical owners; output is the exact raw queue. -/
theorem encoded_entry (b w : ℕ) (q : Degree) (f : Factor) (out : List Bool) (r : Reg)
    (h : ∀ m∈f,m.1.length=q.length) :
    Ticks (TM2.step machine) (f.length*onePrice b w q.length+(factorWire b w f).length+5)
      (input b w q (factorWire b w f) [] (false::out) r)
      (output b w q (factorWire b w f) (AddressQueueLoop.rawQueue b w q f.reverse++out)) := by
  have ht:=scan_entry b w q f [] (false::out) r h
  rw [emitTerms_reverse] at ht
  simpa [AddressQueueLoop.rawQueue,List.append_assoc] using ht

end SharpSparseBases.Algorithm.Binary.CompactEntry
