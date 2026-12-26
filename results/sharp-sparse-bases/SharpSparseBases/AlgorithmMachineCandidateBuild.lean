module
public import SharpSparseBases.AlgorithmMachineWeightScan
public import SharpSparseBases.AlgorithmMachineMaskCount
public import SharpSparseBases.AlgorithmMachineRecordEmit
import Mathlib.Tactic

/-! Actual prepared candidate builder: physical weighted-mask integer
numerator, preserved mark cardinality and positive flag, schoolbook
denominator product, then literal raw candidate record serialization.
No precomputed ratio, mark count, or encoded record is an input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CandidateBuild
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | box | marks | num | countVal | den | flag | D | out
  | weight (b:WeightScan.Bank) | count (b:MaskCount.Bank)
  | mul (b:MultiplicationTM2.Bank) | emit (b:RecordEmit.Bank)
deriving DecidableEq, Repr, Fintype
inductive SkipField | box | marks | num | countVal | D deriving DecidableEq, Repr, Fintype
inductive Phase | weight (p:WeightScan.Phase) | count (p:MaskCount.Phase) | decide
  | mul (p:MultiplicationTM2.Phase) | clearCount | emit (p:RecordEmit.Phase) | skip (f:SkipField) | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.weight .next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def weightSlot:WeightScan.Bank→Bank
  | .mask=>.box | .running=>.num | b=>.weight b
def weightLayout:Layout WeightScan.Alphabet Alphabet:=
  ⟨⟨weightSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def countSlot:MaskCount.Bank→Bank
  | .mask=>.marks | .word=>.countVal | .flag=>.flag | b=>.count b
def countLayout:Layout MaskCount.Alphabet Alphabet:=
  ⟨⟨countSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def mulSlot:MultiplicationTM2.Bank→Bank
  | .multiplier=>.D | .factor=>.countVal | .accumulator=>.den | b=>.mul b
set_option linter.unusedTactic false in
def mulLayout:Layout MultiplicationTM2.Alphabet Alphabet:=
  ⟨⟨mulSlot,by intro a b h;cases a <;> cases b <;> first | rfl | (cases h <;> rfl)⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:RecordEmit.Bank→Bank
  | .num=>.num | .den=>.den | .box=>.box | .marks=>.marks | .out=>.out | b=>.emit b
def emitLayout:Layout RecordEmit.Alphabet Alphabet:=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

def skipSlot:SkipField→Bank
  | .box=>.box | .marks=>.marks | .num=>.num | .countVal=>.countVal | .D=>.D
def skipNext:SkipField→Phase
  | .box=>.skip .marks | .marks=>.skip .num | .num=>.skip .countVal | .countVal=>.skip .D | .D=>.done
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .weight p=>relocate weightLayout Phase.weight (fun _=>.count (.read false)) (WeightScan.machine p)
  | .count p=>relocate countLayout Phase.count (fun _=>.decide) (MaskCount.machine p)
  | .decide=>.pop .flag (fun _ b=>b) (.goto fun | some true=>.mul ⟨.initRead,.done⟩ | _=>.skip .box)
  | .mul p=>relocate mulLayout Phase.mul (fun _=>.clearCount) (MultiplicationTM2.machine p)
  | .clearCount=>.pop .countVal (fun _ b=>b) (.branch Option.isSome (go .clearCount) (go (.emit (.emit .marks .read))))
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.done) (RecordEmit.machine p)
  | .skip f=>.pop (skipSlot f) (fun _ b=>b) (.branch Option.isSome (go (.skip f)) (go (skipNext f)))
  | .done=>.halt

def owners (box marks num countVal den flag D weight out:List Bool):Bank→List Bool
  | .box=>box | .marks=>marks | .num=>num | .countVal=>countVal | .den=>den | .flag=>flag | .D=>D | .out=>out
  | .weight .stream=>weight | _=>[]
def cfg (p:Option Phase) (r:Register) (box marks num countVal den flag D weight out:List Bool):Cfg:=
  ⟨p,r,owners box marks num countVal den flag D weight out⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | weight p=>rw [machine,relocate_calls];exact WeightScan.stack_calls p
  | count p=>rw [machine,relocate_calls];exact MaskCount.stack_calls p
  | decide=>decide
  | mul p=>rw [machine,relocate_calls];exact (MultiplicationTM2.stack_calls p).trans (by decide)
  | clearCount=>decide
  | emit p=>rw [machine,relocate_calls];exact RecordEmit.stack_calls p
  | skip f=>cases f <;> decide
  | done=>decide

theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

theorem weightRun (w D:ℕ) (box marks tail:List Bool) (weights:List ℕ)
    (he:box.length=weights.length) (h:WeightScan.dot box weights<2^w) :
    ∃n≤WeightScan.clock w box.length,Ticks (TM2.step machine) n
      (cfg (some (.weight .next)) none box marks (bits w 0) (bits w 0) [] [] (bits w D).reverse (WeightScan.rawWeights w weights) tail)
      (cfg (some (.count (.read false))) none box marks (bits w (WeightScan.dot box weights)) (bits w 0) [] [] (bits w D).reverse [] tail) := by
  obtain ⟨n,hn,h⟩:=WeightScan.encoded_dot w box weights he h
  refine ⟨n,hn,?_⟩
  apply liftExact weightLayout Phase.weight (fun _=>.count (.read false)) WeightScan.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | num=>exact (hj .running rfl).elim
    | weight b=>cases b <;> first | rfl | exact (hj .stream rfl).elim
    | _=>rfl

theorem countRun (w D N:ℕ) (box marks tail:List Bool) (h:marks.length<2^w) :
    ∃n≤MaskCount.clock w marks.length,Ticks (TM2.step machine) n
      (cfg (some (.count (.read false))) none box marks (bits w N) (bits w 0) [] [] (bits w D).reverse [] tail)
      (cfg (some .decide) none box marks (bits w N) (bits w (MaskCount.ones marks)) [] [decide (0<MaskCount.ones marks)] (bits w D).reverse [] tail) := by
  obtain ⟨n,hn,h⟩:=MaskCount.encoded_count w marks h
  refine ⟨n,hn,?_⟩
  apply liftExact countLayout Phase.count (fun _=>.decide) MaskCount.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | countVal=>exact (hj .word rfl).elim
    | flag=>exact (hj .flag rfl).elim
    | weight b=>cases b <;> rfl
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem decideStep (box marks num count D tail:List Bool) :
    TM2.step machine (cfg (some .decide) none box marks num count [] [true] D [] tail)=
      some (cfg (some (.mul ⟨.initRead,.done⟩)) (some true) box marks num count [] [] D [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)

theorem multiplyRun (w D C N:ℕ) (box marks tail:List Bool)
    (hd:D<2^w) (hc:C<2^w) (hprod:D*C<2^w) :
    ∃n≤20*w^2+17*w+4,∃z,Ticks (TM2.step machine) n
      (cfg (some (.mul ⟨.initRead,.done⟩)) (some true) box marks (bits w N) (bits w C) [] [] (bits w D).reverse [] tail)
      (cfg (some .clearCount) z box marks (bits w N) (bits w C) (bits w (D*C)) [] [] [] tail) := by
  obtain ⟨n,hn,z,h⟩:=MultiplicationTM2.encoded_product w D C hd hc hprod (some true)
  refine ⟨n,hn,z,?_⟩
  apply liftExact mulLayout Phase.mul (fun _=>.clearCount) MultiplicationTM2.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k
    cases k with
    | inner k=>cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | _=>change List.map id _ = _;rw [List.map_id];rfl
  · funext k
    cases k with
    | inner k=>cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | _=>change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj
    cases j with
    | D=>exact (hj .multiplier rfl).elim
    | den=>exact (hj .accumulator rfl).elim
    | weight b=>cases b <;> rfl
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem clearStep (x:Bool) (box marks num count den tail:List Bool) (r:Register) :
    TM2.step machine (cfg (some .clearCount) r box marks num (x::count) den [] [] [] tail)=
      some (cfg (some .clearCount) (some x) box marks num count den [] [] [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)

set_option linter.unusedSimpArgs false in
theorem clearEnd (box marks num den tail:List Bool) (r:Register):
    TM2.step machine (cfg (some .clearCount) r box marks num [] den [] [] [] tail)=
      some (cfg (some (.emit (.emit .marks .read))) none box marks num [] den [] [] [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem clearRun (box marks num count den tail:List Bool) (r:Register) :
    Ticks (TM2.step machine) (count.length+1)
      (cfg (some .clearCount) r box marks num count den [] [] [] tail)
      (cfg (some (.emit (.emit .marks .read))) none box marks num [] den [] [] [] tail) := by
  induction count generalizing r with
  | nil=>simpa using ticks_one (clearEnd box marks num den tail r)
  | cons x xs ih=>simpa [Nat.add_assoc,Nat.add_comm] using
      (ticks_join (ticks_one (clearStep x box marks num xs den tail r)) (ih (some x)))

theorem emitRun (w n d:ℕ) (box marks tail:List Bool) :
    Ticks (TM2.step machine) (RecordEmit.clock w box.length marks.length)
      (cfg (some (.emit (.emit .marks .read))) none box marks (bits w n) [] (bits w d) [] [] [] tail)
      (cfg (some .done) none [] [] [] [] [] [] [] [] (true::(BestLoad.wire w ⟨n,d,Round.payload box marks⟩++tail))) := by
  have h:=RecordEmit.encoded_record w n d box marks tail
  apply liftExact emitLayout Phase.emit (fun _=>.done) RecordEmit.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | box=>exact (hj .box rfl).elim
    | marks=>exact (hj .marks rfl).elim
    | num=>exact (hj .num rfl).elim
    | den=>exact (hj .den rfl).elim
    | out=>exact (hj .out rfl).elim
    | weight b=>cases b <;> rfl
    | _=>rfl

def clock (w K C:ℕ):ℕ:=WeightScan.clock w K+MaskCount.clock w C+1+(20*w^2+17*w+4)+(w+1)+RecordEmit.clock w K C+1

theorem encoded_positive (w D:ℕ) (box marks tail:List Bool) (weights:List ℕ)
    (he:box.length=weights.length) (hn:WeightScan.dot box weights<2^w)
    (hm:marks.length<2^w) (hd:D<2^w) (hprod:D*MaskCount.ones marks<2^w)
    (hpos:0<MaskCount.ones marks) :
    ∃n≤clock w box.length marks.length,
      Ticks (TM2.step machine) n
        (cfg (some (.weight .next)) none box marks (bits w 0) (bits w 0) [] [] (bits w D).reverse (WeightScan.rawWeights w weights) tail)
        (cfg none none [] [] [] [] [] [] [] []
          (true::(BestLoad.wire w ⟨WeightScan.dot box weights,D*MaskCount.ones marks,Round.payload box marks⟩++tail))) := by
  obtain ⟨n,hn',h1⟩:=weightRun w D box marks tail weights he hn
  obtain ⟨m,hm',h2⟩:=countRun w D (WeightScan.dot box weights) box marks tail hm
  rw [decide_eq_true hpos] at h2
  have h3:=ticks_one (decideStep box marks (bits w (WeightScan.dot box weights)) (bits w (MaskCount.ones marks)) (bits w D).reverse tail)
  obtain ⟨k,hk,z,h4⟩:=multiplyRun w D (MaskCount.ones marks) (WeightScan.dot box weights) box marks tail hd
    ((MaskCount.ones_le_length marks).trans_lt hm) hprod
  have h5:=clearRun box marks (bits w (WeightScan.dot box weights)) (bits w (MaskCount.ones marks)) (bits w (D*MaskCount.ones marks)) tail z
  rw [bits_length] at h5
  have h6:=emitRun w (WeightScan.dot box weights) (D*MaskCount.ones marks) box marks tail
  let out:=true::(BestLoad.wire w ⟨WeightScan.dot box weights,D*MaskCount.ones marks,Round.payload box marks⟩++tail)
  have h7:TM2.step machine (cfg (some .done) none [] [] [] [] [] [] [] [] out)=
      some (cfg none none [] [] [] [] [] [] [] [] out):=rfl
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) (ticks_one h7)⟩
  unfold clock
  omega


def state (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩

set_option linter.unusedSimpArgs false in
theorem skipStep (f:SkipField) (st:Bank→List Bool) (x:Bool) (word:List Bool) (r:Register) :
    TM2.step machine (state (some (.skip f)) r (Function.update st (skipSlot f) (x::word)))=
      some (state (some (.skip f)) (some x) (Function.update st (skipSlot f) word)) := by
  simp [TM2.step,TM2.stepAux,machine,state,go,Function.update_self,Function.update_idem]

set_option linter.unusedSimpArgs false in
theorem skipEnd (f:SkipField) (st:Bank→List Bool) (r:Register) :
    TM2.step machine (state (some (.skip f)) r (Function.update st (skipSlot f) []))=
      some (state (some (skipNext f)) none (Function.update st (skipSlot f) [])) := by
  simp [TM2.step,TM2.stepAux,machine,state,go,Function.update_self]

theorem skipRun (f:SkipField) (st:Bank→List Bool) (word:List Bool) (r:Register) :
    Ticks (TM2.step machine) (word.length+1)
      (state (some (.skip f)) r (Function.update st (skipSlot f) word))
      (state (some (skipNext f)) none (Function.update st (skipSlot f) [])) := by
  induction word generalizing r with
  | nil=>simpa using ticks_one (skipEnd f st r)
  | cons x xs ih=>simpa [Nat.add_assoc,Nat.add_comm] using
      (ticks_join (ticks_one (skipStep f st x xs r)) (ih (some x)))

set_option linter.unusedSimpArgs false in
theorem decideZero (box marks num count D tail:List Bool) :
    TM2.step machine (cfg (some .decide) none box marks num count [] [false] D [] tail)=
      some (cfg (some (.skip .box)) (some false) box marks num count [] [] D [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)

theorem skipAll (box marks num count D tail:List Bool) :
    Ticks (TM2.step machine) (box.length+marks.length+num.length+count.length+D.length+5)
      (cfg (some (.skip .box)) (some false) box marks num count [] [] D [] tail)
      (cfg (some .done) none [] [] [] [] [] [] [] [] tail) := by
  have ebox (l:List Bool):Function.update (owners [] marks num count [] [] D [] tail) .box l=owners l marks num count [] [] D [] tail:=by
    funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
  have emarks (l:List Bool):Function.update (owners [] [] num count [] [] D [] tail) .marks l=owners [] l num count [] [] D [] tail:=by
    funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
  have enum (l:List Bool):Function.update (owners [] [] [] count [] [] D [] tail) .num l=owners [] [] l count [] [] D [] tail:=by
    funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
  have ecount (l:List Bool):Function.update (owners [] [] [] [] [] [] D [] tail) .countVal l=owners [] [] [] l [] [] D [] tail:=by
    funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
  have eD (l:List Bool):Function.update (owners [] [] [] [] [] [] [] [] tail) .D l=owners [] [] [] [] [] [] l [] tail:=by
    funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
  have h1:=skipRun .box (owners [] marks num count [] [] D [] tail) box (some false)
  have h2:=skipRun .marks (owners [] [] num count [] [] D [] tail) marks none
  have h3:=skipRun .num (owners [] [] [] count [] [] D [] tail) num none
  have h4:=skipRun .countVal (owners [] [] [] [] [] [] D [] tail) count none
  have h5:=skipRun .D (owners [] [] [] [] [] [] [] [] tail) D none
  simp only [skipSlot,skipNext,ebox,emarks,enum,ecount,eD] at h1 h2 h3 h4 h5
  have H:=ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5
  have he:box.length+1+(marks.length+1)+(num.length+1)+(count.length+1)+(D.length+1)=box.length+marks.length+num.length+count.length+D.length+5:=by omega
  rw [he] at H
  exact H

def zeroClock (w K C:ℕ):ℕ:=WeightScan.clock w K+MaskCount.clock w C+K+C+3*w+7

theorem encoded_zero (w D:ℕ) (box marks tail:List Bool) (weights:List ℕ)
    (he:box.length=weights.length) (hn:WeightScan.dot box weights<2^w)
    (hm:marks.length<2^w) (hz:MaskCount.ones marks=0) :
    ∃n≤zeroClock w box.length marks.length,
      Ticks (TM2.step machine) n
        (cfg (some (.weight .next)) none box marks (bits w 0) (bits w 0) [] [] (bits w D).reverse (WeightScan.rawWeights w weights) tail)
        (cfg none none [] [] [] [] [] [] [] [] tail) := by
  obtain ⟨n,hn',h1⟩:=weightRun w D box marks tail weights he hn
  obtain ⟨m,hm',h2⟩:=countRun w D (WeightScan.dot box weights) box marks tail hm
  rw [hz] at h2
  have h3:=ticks_one (decideZero box marks (bits w (WeightScan.dot box weights)) (bits w 0) (bits w D).reverse tail)
  have h4:=skipAll box marks (bits w (WeightScan.dot box weights)) (bits w 0) (bits w D).reverse tail
  simp only [bits_length,List.length_reverse] at h4
  have h5:TM2.step machine (cfg (some .done) none [] [] [] [] [] [] [] [] tail)=
      some (cfg none none [] [] [] [] [] [] [] [] tail):=rfl
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) (ticks_one h5)⟩
  unfold zeroClock
  omega


def inputSize (w K C T:ℕ):ℕ:=K*(2*w+1)+K+C+3*w+T

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem input_bound (w D:ℕ) (box marks tail:List Bool) (weights:List ℕ)
    (he:box.length=weights.length) :
    Bounded (cfg (some (.weight .next)) none box marks (bits w 0) (bits w 0) [] [] (bits w D).reverse (WeightScan.rawWeights w weights) tail).stk
      (inputSize w box.length marks.length tail.length) := by
  intro k
  cases k with
  | weight b=>cases b <;> simp [cfg,owners,inputSize,WeightScan.rawWeights_length,←he] <;> omega
  | _=>simp [cfg,owners,inputSize,bits_length,List.length_reverse] <;> omega

def totalClock (w K C:ℕ):ℕ:=clock w K C+zeroClock w K C

def ordinaryClock (w K C T:ℕ):ℕ:=
  let n:=totalClock w K C
  n*(1+3*(2*(inputSize w K C T+3*n)+3))

def emitted (w D:ℕ) (box marks tail:List Bool) (weights:List ℕ):List Bool:=
  if 0<MaskCount.ones marks then
    true::(BestLoad.wire w ⟨WeightScan.dot box weights,D*MaskCount.ones marks,Round.payload box marks⟩++tail)
  else tail

theorem encoded_candidate_one_tape (w D:ℕ) (box marks tail:List Bool) (weights:List ℕ)
    (he:box.length=weights.length) (hn:WeightScan.dot box weights<2^w)
    (hm:marks.length<2^w) (hd:D<2^w) (hprod:D*MaskCount.ones marks<2^w) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock w box.length marks.length tail.length,
      TrCfg (cfg none none [] [] [] [] [] [] [] [] (emitted w D box marks tail weights)) z ∧
      Ticks (TM1.step (tr machine)) t
        (packedTape (inputSize w box.length marks.length tail.length)
          (cfg (some (.weight .next)) none box marks (bits w 0) (bits w 0) [] [] (bits w D).reverse (WeightScan.rawWeights w weights) tail)) z := by
  have h:∃n≤totalClock w box.length marks.length,Ticks (TM2.step machine) n
      (cfg (some (.weight .next)) none box marks (bits w 0) (bits w 0) [] [] (bits w D).reverse (WeightScan.rawWeights w weights) tail)
      (cfg none none [] [] [] [] [] [] [] [] (emitted w D box marks tail weights)) := by
    by_cases hp:0<MaskCount.ones marks
    · obtain ⟨n,ht,hr⟩:=encoded_positive w D box marks tail weights he hn hm hd hprod hp
      exact ⟨n,ht.trans (Nat.le_add_right ..),by simpa [emitted,hp] using hr⟩
    · obtain ⟨n,ht,hr⟩:=encoded_zero w D box marks tail weights he hn hm (by omega)
      exact ⟨n,ht.trans (Nat.le_add_left ..),by simpa [emitted,hp] using hr⟩
  obtain ⟨n,ht,hr⟩:=h
  have hb:=input_bound w D box marks tail weights he
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine hr (packedTape_related _ _ hb) _ 3 hb stack_calls
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul ht (by omega)

end SharpSparseBases.Algorithm.Binary.CandidateBuild
