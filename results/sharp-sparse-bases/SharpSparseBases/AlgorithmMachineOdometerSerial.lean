module
public import SharpSparseBases.AlgorithmMachineOdometerRead
public import SharpSparseBases.AlgorithmMachineUnaryBinary
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineCoordinateEmit
public import SharpSparseBases.AlgorithmMachineKeyRecordEmit
public import SharpSparseBases.AlgorithmMachineCompactRow

/-! Actual odometer digit serialization. Reads each used unary block,
converts by physical binary increment, and prepends a coordinate to
a degree. Input digit order is least-significant first. The entire
odometer source and fixed zero template are restored; one actual
reversed compact key record is prepended to the aggregate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.OdometerSerial
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | source | saved | used | template | copyWork | word | incWork | degree | coordWork | recordWork | keys
deriving DecidableEq, Repr, Fintype
inductive Phase | init | read (p : OdometerRead.Phase) | copy (p : CompactCopy.Phase)
  | convert (p : UnaryBinary.Phase) | coord (p : CoordinateEmit.Phase)
  | restore (p : OdometerRead.Phase) | record (p : KeyRecordEmit.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def readSlot : OdometerRead.Bank→Bank | .source=>.source | .save=>.saved | .used=>.used
def readLayout : Layout OdometerRead.Alphabet Alphabet :=
  ⟨⟨readSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copySlot : CompactCopy.Bank→Bank | .source=>.template | .work=>.copyWork | .out=>.word
def copyLayout : Layout CompactCopy.Alphabet Alphabet :=
  ⟨⟨copySlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def convertSlot : UnaryBinary.Bank→Bank | .count=>.used | .word=>.word | .work=>.incWork
def convertLayout : Layout UnaryBinary.Alphabet Alphabet :=
  ⟨⟨convertSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def coordSlot : CoordinateEmit.Bank→Bank | .word=>.word | .rev=>.coordWork | .degree=>.degree
def coordLayout : Layout CoordinateEmit.Alphabet Alphabet :=
  ⟨⟨coordSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def recordSlot : KeyRecordEmit.Bank→Bank | .degree=>.degree | .work=>.recordWork | .keys=>.keys
def recordLayout : Layout KeyRecordEmit.Alphabet Alphabet :=
  ⟨⟨recordSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

def readFinish (r : Reg) : Phase := if r=some true then .copy .take else .restore .restore
def machine : Phase→Stmt
  | .init=>.push .degree (fun _=>false) (.goto fun _=>.read .next)
  | .read p=>relocate readLayout Phase.read readFinish (OdometerRead.machine p)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.convert .next) (CompactCopy.machine p)
  | .convert p=>relocate convertLayout Phase.convert (fun _=>.coord .start) (UnaryBinary.machine p)
  | .coord p=>relocate coordLayout Phase.coord (fun _=>.read .next) (CoordinateEmit.machine p)
  | .restore p=>relocate readLayout Phase.restore (fun _=>.record .reverse) (OdometerRead.machine p)
  | .record p=>relocate recordLayout Phase.record (fun _=>.done) (KeyRecordEmit.machine p)
  | .done=>.halt

def owners (source saved used template word degree keys : List Bool) : Bank→List Bool
  | .source=>source | .saved=>saved | .used=>used | .template=>template | .word=>word
  | .degree=>degree | .keys=>keys | _=>[]
def cfg (p : Phase) (r : Reg) (source saved used template word degree keys : List Bool) : Cfg :=
  ⟨some p,r,owners source saved used template word degree keys⟩

def digitWire (ds : List (ℕ×ℕ)) : List Bool :=
  ds.flatMap (fun d=>OdometerRead.digit d.1 d.2)++[false]

def currentDegree (ds : List (ℕ×ℕ)) : Degree := (ds.map Prod.snd).reverse

def input (b : ℕ) (ds : List (ℕ×ℕ)) (keys : List Bool) : Cfg :=
  cfg .init none (digitWire ds) [] [] (bits b 0) [] [] keys

def output (b : ℕ) (ds : List (ℕ×ℕ)) (keys : List Bool) : Cfg :=
  ⟨none,none,owners (digitWire ds) [] [] (bits b 0) [] []
    ((CompactRow.keyWire b (currentDegree ds)).reverse++keys)⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | read p | restore p=>rw [machine,relocate_calls];exact OdometerRead.stack_calls p
  | copy p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | convert p=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
  | coord p=>rw [machine,relocate_calls];exact CoordinateEmit.stack_calls p
  | record p=>rw [machine,relocate_calls];exact KeyRecordEmit.stack_calls p
  | init | done=>decide

private theorem readGet {s : Bank→List Bool} {t : OdometerRead.Bank→List Bool}
    (h : project readLayout s=t) (k : OdometerRead.Bank) : s (readSlot k)=t k := by
  have hh:=congrFun h k;change (s (readSlot k)).map id=t k at hh;simpa using hh
private theorem copyGet {s : Bank→List Bool} {t : CompactCopy.Bank→List Bool}
    (h : project copyLayout s=t) (k : CompactCopy.Bank) : s (copySlot k)=t k := by
  have hh:=congrFun h k;change (s (copySlot k)).map id=t k at hh;simpa using hh
private theorem convGet {s : Bank→List Bool} {t : UnaryBinary.Bank→List Bool}
    (h : project convertLayout s=t) (k : UnaryBinary.Bank) : s (convertSlot k)=t k := by
  have hh:=congrFun h k;change (s (convertSlot k)).map id=t k at hh;simpa using hh
private theorem coordGet {s : Bank→List Bool} {t : CoordinateEmit.Bank→List Bool}
    (h : project coordLayout s=t) (k : CoordinateEmit.Bank) : s (coordSlot k)=t k := by
  have hh:=congrFun h k;change (s (coordSlot k)).map id=t k at hh;simpa using hh
private theorem recordGet {s : Bank→List Bool} {t : KeyRecordEmit.Bank→List Bool}
    (h : project recordLayout s=t) (k : KeyRecordEmit.Bank) : s (recordSlot k)=t k := by
  have hh:=congrFun h k;change (s (recordSlot k)).map id=t k at hh;simpa using hh

def readState (b : ℕ) (source saved degree keys : List Bool) (r : Reg) : Cfg :=
  cfg (.read .next) r source saved [] (bits b 0) [] degree keys

def digitPrice (b a n : ℕ) : ℕ := a+n+4+(2*b+3)+(n*(2*b+3)+2)+(3*b+6)

theorem one_digit (b a n : ℕ) (tail saved degree keys : List Bool) (r : Reg) (hn : n<2^b) :
    Ticks (TM2.step machine) (digitPrice b a n)
      (readState b (OdometerRead.digit a n++tail) saved degree keys r)
      (readState b tail ((OdometerRead.digit a n).reverse++saved)
        (true::CoeffLoad.bitField (bits b n)++degree) keys none) := by
  let save':=(OdometerRead.digit a n).reverse++saved
  let templ:=bits b 0
  let tokens:=List.replicate n true
  let start:=readState b (OdometerRead.digit a n++tail) saved degree keys r
  have h₁:=OdometerRead.digit_run a n tail saved r
  have hr : Related readLayout Phase.read readFinish
      (OdometerRead.cfg .next r (OdometerRead.digit a n++tail) saved []) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (start.stk (readSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish OdometerRead.machine machine (fun _=>rfl) h₁ hr
  have heq : s=owners tail save' tokens templ [] degree keys := by
    funext k
    cases k with
    | source=>exact readGet hsv .source
    | saved=>exact readGet hsv .save
    | used=>exact readGet hsv .used
    | template | copyWork | word | incWork | degree | coordWork | recordWork | keys=>apply hsf;intro j;cases j <;> decide
  subst s
  have h₂:=CompactCopy.encoded_copy templ [] (some true)
  have hr₂ : Related copyLayout Phase.copy (fun _=>.convert .next)
      (CompactCopy.cfg .take (some true) templ [] [])
      (cfg (.copy .take) (some true) tail save' tokens templ [] degree keys) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners tail save' tokens templ [] degree keys) (copySlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs₂,hsv₂,hsf₂⟩:=halt_to_next copyLayout Phase.copy (fun _=>.convert .next)
    CompactCopy.machine machine (fun _=>rfl) h₂ hr₂
  have heq₂ : s=owners tail save' tokens templ templ degree keys := by
    funext k
    cases k with
    | template=>exact copyGet hsv₂ .source
    | copyWork=>exact copyGet hsv₂ .work
    | word=>
      change s .word=templ
      have hh:=copyGet hsv₂ .out
      change s .word=templ++[] at hh
      simpa using hh
    | source | saved | used | incWork | degree | coordWork | recordWork | keys=>apply hsf₂;intro j;cases j <;> decide
  subst s
  have h₃:=UnaryBinary.encoded_convert b n none hn
  have hr₃ : Related convertLayout Phase.convert (fun _=>.coord .start)
      (UnaryBinary.cfg .next none tokens templ [])
      (cfg (.convert .next) none tail save' tokens templ templ degree keys) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners tail save' tokens templ templ degree keys) (convertSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs₃,hsv₃,hsf₃⟩:=halt_to_next convertLayout Phase.convert (fun _=>.coord .start)
    UnaryBinary.machine machine (fun _=>rfl) h₃ hr₃
  have heq₃ : s=owners tail save' [] templ (bits b n) degree keys := by
    funext k
    cases k with
    | used=>exact convGet hsv₃ .count
    | word=>exact convGet hsv₃ .word
    | incWork=>exact convGet hsv₃ .work
    | source | saved | template | copyWork | degree | coordWork | recordWork | keys=>apply hsf₃;intro j;cases j <;> decide
  subst s
  have h₄:=CoordinateEmit.encoded_coordinate (bits b n) degree none
  have hr₄ : Related coordLayout Phase.coord (fun _=>.read .next)
      (CoordinateEmit.cfg .start none (bits b n) [] degree)
      (cfg (.coord .start) none tail save' [] templ (bits b n) degree keys) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners tail save' [] templ (bits b n) degree keys) (coordSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs₄,hsv₄,hsf₄⟩:=halt_to_next coordLayout Phase.coord (fun _=>.read .next)
    CoordinateEmit.machine machine (fun _=>rfl) h₄ hr₄
  have heq₄ : s=owners tail save' [] templ [] (true::CoeffLoad.bitField (bits b n)++degree) keys := by
    funext k
    cases k with
    | word=>exact coordGet hsv₄ .word
    | coordWork=>exact coordGet hsv₄ .rev
    | degree=>exact coordGet hsv₄ .degree
    | source | saved | used | template | copyWork | incWork | recordWork | keys=>apply hsf₄;intro j;cases j <;> decide
  subst s
  have hs' : Ticks (TM2.step machine) (a+n+4) start (cfg (.copy .take) (some true) tail save' tokens templ [] degree keys):=by
    simpa [readFinish,cfg] using hs
  have hfin:=ticks_join (ticks_join (ticks_join hs' hs₂) hs₃) hs₄
  simpa [digitPrice,templ,bits_length,readState,cfg,save',start] using hfin


def emitDegree (b : ℕ) : List (ℕ×ℕ)→List Bool→List Bool
  | [],degree=>degree
  | d::ds,degree=>emitDegree b ds (true::CoeffLoad.bitField (bits b d.2)++degree)

theorem emitDegree_exact (b : ℕ) (ds : List (ℕ×ℕ)) (degree : List Bool) :
    emitDegree b ds degree=(currentDegree ds).flatMap (fun x=>true::CoeffLoad.bitField (bits b x))++degree := by
  induction ds generalizing degree with
  | nil=>rfl
  | cons d ds ih=>
    rw [emitDegree,ih]
    simp [currentDegree,List.reverse_cons,List.flatMap_append,List.append_assoc]

theorem scan_digits (b : ℕ) (ds : List (ℕ×ℕ)) (saved degree keys : List Bool) (r : Reg)
    (h : ∀ d∈ds,d.2<2^b) :
    Ticks (TM2.step machine) ((ds.map fun d=>digitPrice b d.1 d.2).sum+
      (digitWire ds).length+saved.length+2*(emitDegree b ds degree).length+9)
      (readState b (digitWire ds) saved degree keys r)
      ⟨none,none,owners (saved.reverse++digitWire ds) [] [] (bits b 0) [] []
        ((CompactRecord.record (emitDegree b ds degree) []).reverse++keys)⟩ := by
  induction ds generalizing saved degree r with
  | nil=>
    let templ:=bits b 0
    let start:=readState b [false] saved degree keys r
    have h₁:=OdometerRead.digit_end [] saved r
    have hr : Related readLayout Phase.read readFinish
      (OdometerRead.cfg .next r [false] saved []) start := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change (start.stk (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read readFinish OdometerRead.machine machine
      (fun _=>rfl) h₁ hr
    have heq : s=owners [] (false::saved) [] templ [] degree keys := by
      funext k
      cases k with
      | source=>exact readGet hsv .source
      | saved=>exact readGet hsv .save
      | used=>exact readGet hsv .used
      | template | copyWork | word | incWork | degree | coordWork | recordWork | keys=>apply hsf;intro j;cases j <;> decide
    subst s
    have h₂:=OdometerRead.restore_all [] (false::saved) [] (some false)
    have hr₂ : Related readLayout Phase.restore (fun _=>.record .reverse)
        (OdometerRead.cfg .restore (some false) [] (false::saved) [])
        (cfg (.restore .restore) (some false) [] (false::saved) [] templ [] degree keys) := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change ((owners [] (false::saved) [] templ [] degree keys) (readSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨s,hs₂,hsv₂,hsf₂⟩:=halt_to_next readLayout Phase.restore (fun _=>.record .reverse)
      OdometerRead.machine machine (fun _=>rfl) h₂ hr₂
    let source:=saved.reverse++[false]
    have heq₂ : s=owners source [] [] templ [] degree keys := by
      funext k
      cases k with
      | source=>
        change s .source=source
        have hh:=readGet hsv₂ .source
        change s .source=(false::saved).reverse++[] at hh
        simpa [source,List.reverse_cons,List.append_assoc] using hh
      | saved=>exact readGet hsv₂ .save
      | used=>exact readGet hsv₂ .used
      | template | copyWork | word | incWork | degree | coordWork | recordWork | keys=>apply hsf₂;intro j;cases j <;> decide
    subst s
    have h₃:=KeyRecordEmit.encoded_key_record degree keys none
    have hr₃ : Related recordLayout Phase.record (fun _=>.done)
        (KeyRecordEmit.cfg .reverse none degree [] keys)
        (cfg (.record .reverse) none source [] [] templ [] degree keys) := by
      refine ⟨rfl,rfl,?_⟩
      funext k;change ((owners source [] [] templ [] degree keys) (recordSlot k)).map id=_
      rw [List.map_id];cases k <;> rfl
    obtain ⟨s,hs₃,hsv₃,hsf₃⟩:=halt_to_next recordLayout Phase.record (fun _=>.done)
      KeyRecordEmit.machine machine (fun _=>rfl) h₃ hr₃
    let keys':=(CompactRecord.record degree []).reverse++keys
    have heq₃ : s=owners source [] [] templ [] [] keys' := by
      funext k
      cases k with
      | degree=>exact recordGet hsv₃ .degree
      | recordWork=>exact recordGet hsv₃ .work
      | keys=>exact recordGet hsv₃ .keys
      | source | saved | used | template | copyWork | word | incWork | coordWork=>apply hsf₃;intro j;cases j <;> decide
    subst s
    have hlast : TM2.step machine (cfg .done none source [] [] templ [] [] keys')=
      some ⟨none,none,owners source [] [] templ [] [] keys'⟩:=rfl
    have hs' : Ticks (TM2.step machine) 2 start (cfg (.restore .restore) (some false) [] (false::saved) [] templ [] degree keys):=by
      simpa [readFinish,cfg] using hs
    have hfin:=ticks_join (ticks_join (ticks_join hs' hs₂) hs₃) (ticks_one hlast)
    simp only [List.map_nil,List.sum_nil,digitWire,List.flatMap_nil,List.nil_append,List.length_singleton,zero_add,emitDegree]
    convert hfin using 1
    simp;omega
  | cons d ds ih=>
    have hwire : digitWire (d::ds)=OdometerRead.digit d.1 d.2++digitWire ds:=by
      simp [digitWire,List.append_assoc]
    have h₁:=one_digit b d.1 d.2 (digitWire ds) saved degree keys r (h d (by simp))
    have h₂:=ih ((OdometerRead.digit d.1 d.2).reverse++saved)
      (true::CoeffLoad.bitField (bits b d.2)++degree) none (fun x hx=>h x (by simp [hx]))
    have ht:=ticks_join h₁ h₂
    simp only [List.reverse_append,List.reverse_reverse,List.length_append,List.length_reverse] at ht
    rw [hwire]
    simpa [emitDegree,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht

def serialPrice (b : ℕ) (ds : List (ℕ×ℕ)) : ℕ :=
  (ds.map fun d=>digitPrice b d.1 d.2).sum+(digitWire ds).length+
    2*(AddressPair.degreeSingle b (currentDegree ds)).length+10

theorem encoded_key (b : ℕ) (ds : List (ℕ×ℕ)) (keys : List Bool)
    (h : ∀ d∈ds,d.2<2^b) :
    Ticks (TM2.step machine) (serialPrice b ds) (input b ds keys) (output b ds keys) := by
  have h₁ : TM2.step machine (input b ds keys)=some (readState b (digitWire ds) [] [false] keys none) := by
    simp [TM2.step,TM2.stepAux,machine,input,readState,cfg,owners]
    funext k;cases k <;> rfl
  have h₂:=scan_digits b ds [] [false] keys none h
  rw [emitDegree_exact] at h₂
  change Ticks (TM2.step machine) _ _ _ at h₂
  have he : (currentDegree ds).flatMap (fun x=>true::CoeffLoad.bitField (bits b x))++[false]=
    AddressPair.degreeSingle b (currentDegree ds):=rfl
  rw [he] at h₂
  have ht:=ticks_join (ticks_one h₁) h₂
  simp only [List.length_nil,List.reverse_nil,List.nil_append,add_zero] at ht
  have htime : 1+((ds.map fun d=>digitPrice b d.1 d.2).sum+(digitWire ds).length+
    2*(AddressPair.degreeSingle b (currentDegree ds)).length+9)=serialPrice b ds := by
      unfold serialPrice;omega
  rw [htime] at ht
  exact ht


theorem digitPrice_bound (b a n : ℕ) :
    digitPrice b a n≤20*(b+1)*(OdometerRead.digit a n).length := by
  unfold digitPrice OdometerRead.digit
  simp only [List.length_cons,List.length_append,List.length_replicate]
  nlinarith

theorem digitWire_length_ge (ds : List (ℕ×ℕ)) : ds.length≤(digitWire ds).length := by
  induction ds with
  | nil=>simp
  | cons d ds ih=>
    have h : digitWire (d::ds)=OdometerRead.digit d.1 d.2++digitWire ds := by
      simp [digitWire,List.append_assoc]
    rw [h]
    simp only [List.length_cons,List.length_append,OdometerRead.digit,List.length_replicate]
    omega

private theorem digitsPrice_bound (b : ℕ) (ds : List (ℕ×ℕ)) :
    (ds.map fun d=>digitPrice b d.1 d.2).sum≤20*(b+1)*(digitWire ds).length := by
  induction ds with
  | nil=>simp
  | cons d ds ih=>
    have h₁:=digitPrice_bound b d.1 d.2
    have h : digitWire (d::ds)=OdometerRead.digit d.1 d.2++digitWire ds := by
      simp [digitWire,List.append_assoc]
    rw [h]
    simp only [List.map_cons,List.sum_cons,List.length_append]
    rw [Nat.mul_add (20*(b+1))]
    exact Nat.add_le_add h₁ ih

theorem serialPrice_bound (b : ℕ) (ds : List (ℕ×ℕ)) :
    serialPrice b ds≤100*(b+1)*(digitWire ds).length+20 := by
  have hd:=digitWire_length_ge ds
  have hp:=digitsPrice_bound b ds
  have h₁:=Nat.mul_le_mul_left (2*b+2) hd
  unfold serialPrice
  rw [AddressPair.degreeSingle_length]
  simp only [currentDegree,List.length_reverse,List.length_map]
  nlinarith

end SharpSparseBases.Algorithm.Binary.OdometerSerial
