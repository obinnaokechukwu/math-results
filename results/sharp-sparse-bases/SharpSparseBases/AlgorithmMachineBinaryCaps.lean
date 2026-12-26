module
public import SharpSparseBases.AlgorithmMachineBinaryUnaryCount
public import SharpSparseBases.AlgorithmMachineCompactRecord
public import SharpSparseBases.AlgorithmMachineOdometerInit

/-! Actual fixed-width binary capacity record list to the physical unary
capacity-record ABI. Original compact binary records restored. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BinaryCaps
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | convert (k : BinaryUnaryCount.Bank) | source | save | dummy | rev | out
deriving DecidableEq, Repr, Fintype
inductive Phase | read (p : CompactRecord.Phase) | convert (p : BinaryUnaryCount.Phase)
  | tag | emit | restore (p : CompactRecord.Phase) | reverse | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def readSlot : CompactRecord.Bank→Bank
  | .source=>.source | .save=>.save | .first=>.convert .word | .second=>.dummy
def readLayout : Layout CompactRecord.Alphabet Alphabet :=
  ⟨⟨readSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def convLayout : Layout BinaryUnaryCount.Alphabet Alphabet :=
  ⟨⟨Bank.convert,fun _ _ h=>Bank.convert.inj h⟩,fun _=>Equiv.refl Bool⟩
def readFinish (r : Reg) : Phase := if r=some true then .convert .next else .restore .restore
def go (p : Phase) : Stmt := .goto fun _=>p
def push (b : Bank) (x : Bool) (p : Stmt) : Stmt := .push b (fun _=>x) p
def machine : Phase→Stmt
  | .read p=>relocate readLayout Phase.read readFinish (CompactRecord.machine p)
  | .convert p=>relocate convLayout Phase.convert (fun _=>.tag) (BinaryUnaryCount.machine p)
  | .restore p=>relocate readLayout Phase.restore (fun _=>.reverse) (CompactRecord.machine p)
  | .tag=>push .rev true (go .emit)
  | .emit=>.pop (.convert .count) (fun _ x=>x) (.branch Option.isSome (push .rev true (go .emit))
      (push .rev false (go (.read .next))))
  | .reverse=>.pop .rev (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun r=>r.getD false) (go .reverse)) (go .done))
  | .done=>.halt

def owners (word count src save rev out : List Bool) : Bank→List Bool
  | .convert k=>BinaryUnaryCount.owners word count [] k
  | .source=>src | .save=>save | .dummy=>[] | .rev=>rev | .out=>out
def cfg (p : Phase) (r : Reg) (word count src save rev out : List Bool) : Cfg :=
  ⟨some p,r,owners word count src save rev out⟩

def binaryRecord (b c : ℕ) : List Bool := CompactRecord.record (bits b c).reverse []
def binaryWire (b : ℕ) (caps : Degree) : List Bool := caps.flatMap (binaryRecord b)++[false]
def input (b : ℕ) (caps : Degree) : Cfg := cfg (.read .next) none [] [] (binaryWire b caps) [] [] [false]
def output (b : ℕ) (caps : Degree) : Cfg := ⟨none,none,owners [] [] (binaryWire b caps) [] [] (OdometerInit.capsWire caps)⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | read p | restore p=>rw [machine,relocate_calls];exact CompactRecord.stack_calls p
  | convert p=>rw [machine,relocate_calls];exact BinaryUnaryCount.stack_calls p
  | tag | emit | reverse | done=>decide

private theorem readGet {s : Bank→List Bool} {t : CompactRecord.Bank→List Bool}
    (h : project readLayout s=t) (k : CompactRecord.Bank) : s (readSlot k)=t k := by
  have hh:=congrFun h k;change (s (readSlot k)).map id=t k at hh;simpa using hh
private theorem convGet {s : Bank→List Bool} {t : BinaryUnaryCount.Bank→List Bool}
    (h : project convLayout s=t) (k : BinaryUnaryCount.Bank) : s (.convert k)=t k := by
  have hh:=congrFun h k;change (s (.convert k)).map id=t k at hh;simpa using hh
private theorem read_frame {s t : Bank→List Bool} (h : ∀ j, (∀ k,j≠readLayout.slot k)→t j=s j)
    (j : Bank) (h1 : j≠.source) (h2 : j≠.save) (h3 : j≠.convert .word) (h4 : j≠.dummy) :
    t j=s j := by apply h;intro k;cases k <;> assumption

set_option linter.unusedSimpArgs false in
private theorem emitStep (x : Bool) (count src save rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .emit r [] (x::count) src save rev out)=
      some (cfg .emit (some x) [] count src save (true::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,BinaryUnaryCount.owners,push,go,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> rfl)

private theorem emit_run (count src save rev out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (count.length+1) (cfg .emit r [] count src save rev out)
      (cfg (.read .next) none [] [] src save (false::(List.replicate count.length true++rev)) out) := by
  induction count generalizing rev r with
  | nil=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,BinaryUnaryCount.owners,push,go,Function.update]
    funext k;cases k <;> first | rfl | (rename_i j;cases j <;> rfl)
  | cons x xs ih=>
    have ht:=Ticks.cons (emitStep x xs src save rev out r) (ih (true::rev) (some x))
    have he : List.replicate xs.length true++true::rev=List.replicate (xs.length+1) true++rev := by
      rw [List.replicate_succ',List.append_assoc];rfl
    rw [he] at ht
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

def onePrice (b c : ℕ) : ℕ := b*(3*c+6)+c+8

theorem one_cap (b c : ℕ) (tail save rev out : List Bool) (r : Reg) (hc : c<2^b) :
    ∃ n≤onePrice b c,Ticks (TM2.step machine) n
      (cfg (.read .next) r [] [] (binaryRecord b c++tail) save rev out)
      (cfg (.read .next) none [] [] tail ((binaryRecord b c).reverse++save)
        ((OdometerInit.capRecord c).reverse++rev) out) := by
  let word:=(bits b c).reverse
  let saved:=(binaryRecord b c).reverse++save
  let start:=cfg (.read .next) r [] [] (binaryRecord b c++tail) save rev out
  have h₁:=CompactRecord.record_run word [] tail save r
  have hr : Related readLayout Phase.read readFinish
      (CompactRecord.cfg .next r (CompactRecord.record word []++tail) save [] []) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (start.stk (readSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish CompactRecord.machine machine (fun _=>rfl) h₁ hr
  have heq : s=owners word [] tail saved rev out := by
    funext k
    cases k with
    | source=>exact readGet hsv .source
    | save=>exact readGet hsv .save
    | dummy=>exact readGet hsv .second
    | rev | out=>apply read_frame hsf <;> decide
    | convert j=>cases j with
      | word=>exact readGet hsv .first
      | count | work=>apply read_frame hsf <;> decide
  subst s
  -- The converter's first pop overwrites the register. Use its actual scan
  -- proof with the physical inherited register rather than resetting data.
  obtain ⟨n,hn,hconv⟩:=BinaryUnaryCount.scan_bits word 0 (some true)
  dsimp [word] at hn hconv
  rw [BinaryUnaryCount.foldValue_reverse,value_bits hc] at hn hconv
  simp only [List.length_reverse,bits_length,mul_zero,zero_add] at hn hconv
  have hr' : Related convLayout Phase.convert (fun _=>.tag)
      (BinaryUnaryCount.cfg .next (some true) word [] [])
      ⟨some (.convert .next),some true,owners word [] tail saved rev out⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners word [] tail saved rev out) (.convert k)).map id=_
    rw [List.map_id];rfl
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next convLayout Phase.convert (fun _=>.tag)
    BinaryUnaryCount.machine machine (fun _=>rfl) hconv hr'
  have heq' : t=owners [] (List.replicate c true) tail saved rev out := by
    funext k
    cases k with
    | convert j=>exact convGet htv j
    | source | save | dummy | rev | out=>apply htf;intro j;cases j <;> decide +revert
  subst t
  have htag : TM2.step machine ⟨some .tag,none,owners [] (List.replicate c true) tail saved rev out⟩=
      some (cfg .emit none [] (List.replicate c true) tail saved (true::rev) out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,push,go]
    funext k;cases k <;> rfl
  have h₄:=emit_run (List.replicate c true) tail saved (true::rev) out none
  have h₁' : Ticks (TM2.step machine) (2*b+4) start
      ⟨some (.convert .next),some true,owners word [] tail saved rev out⟩:=by
    simpa [word,readFinish,bits_length] using hs
  have hfin:=ticks_join (ticks_join (ticks_join h₁' ht) (ticks_one htag)) h₄
  refine ⟨2*b+4+n+1+(c+1),?_,?_⟩
  · unfold onePrice; nlinarith
  · simpa [start,word,saved,OdometerInit.capRecord,List.reverse_cons,List.reverse_append,List.append_assoc] using hfin

set_option linter.unusedSimpArgs false in
private theorem reverseStep (x : Bool) (src rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .reverse r [] [] src [] (x::rev) out)=
      some (cfg .reverse (some x) [] [] src [] rev (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

theorem reverse_run (src rev out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (rev.length+2) (cfg .reverse r [] [] src [] rev out)
      ⟨none,none,owners [] [] src [] [] (rev.reverse++out)⟩ := by
  induction rev generalizing out r with
  | nil=>
    have h : TM2.step machine (cfg .reverse r [] [] src [] [] out)=some (cfg .done none [] [] src [] [] out) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
    have h' : TM2.step machine (cfg .done none [] [] src [] [] out)=some ⟨none,none,owners [] [] src [] [] out⟩:=rfl
    exact .cons h (.cons h' (.nil _))
  | cons x xs ih=>
    have ht:=Ticks.cons (reverseStep x src xs out r) (ih (x::out) (some x))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

def scanPrice (b : ℕ) (caps : Degree) (save rev : List Bool) : ℕ :=
  (caps.map (onePrice b)).sum+(binaryWire b caps).length+save.length+rev.length+
    (caps.flatMap OdometerInit.capRecord).length+6

theorem scan_caps (b : ℕ) (caps : Degree) (save rev out : List Bool) (r : Reg) (hc : ∀ c∈caps,c<2^b) :
    ∃ n≤scanPrice b caps save rev,Ticks (TM2.step machine) n
      (cfg (.read .next) r [] [] (binaryWire b caps) save rev out)
      ⟨none,none,owners [] [] (save.reverse++binaryWire b caps) [] []
        (rev.reverse++caps.flatMap OdometerInit.capRecord++out)⟩ := by
  induction caps generalizing save rev out r with
  | nil=>
    let start:=cfg (.read .next) r [] [] [false] save rev out
    have hp:=CompactRecord.record_end [] save r
    have hr : Related readLayout Phase.read readFinish
        (CompactRecord.cfg .next r [false] save [] []) start := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change (start.stk (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish CompactRecord.machine machine (fun _=>rfl) hp hr
    have heq : s=owners [] [] [] (false::save) rev out := by
      funext k
      cases k with
      | source=>exact readGet hsv .source
      | save=>exact readGet hsv .save
      | dummy=>exact readGet hsv .second
      | rev | out=>apply read_frame hsf <;> decide
      | convert j=>cases j with
        | word=>exact readGet hsv .first
        | count | work=>apply read_frame hsf <;> decide
    subst s
    have hrest:=CompactRecord.restore_all [] (false::save) [] [] (some false)
    have hrel : Related readLayout Phase.restore (fun _=>.reverse)
        (CompactRecord.cfg .restore (some false) [] (false::save) [] [])
        ⟨some (.restore .restore),some false,owners [] [] [] (false::save) rev out⟩ := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change ((owners [] [] [] (false::save) rev out) (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨t,ht,htv,htf⟩:=halt_to_next readLayout Phase.restore (fun _=>.reverse) CompactRecord.machine machine (fun _=>rfl) hrest hrel
    have heq' : t=owners [] [] (save.reverse++[false]) [] rev out := by
      funext k
      cases k with
      | source=>
        change t .source=save.reverse++[false]
        have hh:=readGet htv .source
        change t .source=(false::save).reverse++[] at hh
        simpa [List.reverse_cons,List.append_assoc] using hh
      | save=>exact readGet htv .save
      | dummy=>exact readGet htv .second
      | rev | out=>apply read_frame htf <;> decide
      | convert j=>cases j with
        | word=>exact readGet htv .first
        | count | work=>apply read_frame htf <;> decide
    subst t
    have hrev:=reverse_run (save.reverse++[false]) rev out none
    have hs' : Ticks (TM2.step machine) 2 start
        ⟨some (.restore .restore),some false,owners [] [] [] (false::save) rev out⟩:=by
      simpa [readFinish] using hs
    refine ⟨2+((false::save).length+2)+(rev.length+2),by simp [scanPrice,binaryWire];omega,?_⟩
    simpa [binaryWire,start,cfg] using ticks_join (ticks_join hs' ht) hrev
  | cons c cs ih=>
    obtain ⟨n,hn,h₁⟩:=one_cap b c (binaryWire b cs) save rev out r (hc c (by simp))
    obtain ⟨t,ht,h₂⟩:=ih ((binaryRecord b c).reverse++save) ((OdometerInit.capRecord c).reverse++rev) out none
      (fun x hx=>hc x (by simp [hx]))
    have hs : binaryWire b (c::cs)=binaryRecord b c++binaryWire b cs := by simp [binaryWire,List.append_assoc]
    refine ⟨n+t,?_,?_⟩
    · simp only [scanPrice,List.map_cons,List.sum_cons,List.length_append,List.length_reverse,List.flatMap_cons,hs] at ht ⊢
      omega
    · simpa [hs,List.reverse_append,List.reverse_reverse,List.flatMap_cons,List.append_assoc] using ticks_join h₁ h₂

theorem encoded_caps (b : ℕ) (caps : Degree) (hc : ∀ c∈caps,c<2^b) :
    ∃ n≤scanPrice b caps [] [],Ticks (TM2.step machine) n (input b caps) (output b caps) := by
  obtain ⟨n,hn,ht⟩:=scan_caps b caps [] [] [false] none hc
  exact ⟨n,hn,by simpa [input,output,OdometerInit.capsWire] using ht⟩

end SharpSparseBases.Algorithm.Binary.BinaryCaps
