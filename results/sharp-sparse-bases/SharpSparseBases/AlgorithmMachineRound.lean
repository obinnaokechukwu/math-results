module
public import SharpSparseBases.AlgorithmMachineBestScanSource
public import SharpSparseBases.AlgorithmMachineControllerTape
import Mathlib.Tactic

/-! Literal paid scan → parse winning masks → union → remove controller.
The input records are a prepared stream of positive candidate ratios and
two actual length-prefixed bit masks. All intermediate words share the
actual assigned banks; the chosen result is not supplied to the machine. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.Round
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | scan (b:BestScan.Bank) | count | rev | box | marks
  | current | remaining | maskRev | nextBox | nextRemaining
deriving DecidableEq, Repr, Fintype
inductive Phase
  | scan (p:BestScan.Phase) | parse (mark:Bool) (p:FieldParse.Phase)
  | bitmap (remove:Bool) (p:Bitmap.Phase) | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.scan (.next false)⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def scanLayout:Layout BestScan.Alphabet Alphabet:=
  ⟨⟨Bank.scan,fun _ _ h=>Bank.scan.inj h⟩,fun _=>Equiv.refl Bool⟩
def payloadBank:Bank:=.scan (.record false .payload)
def parseSlot (mark:Bool):FieldParse.Bank→Bank
  | .stream=>payloadBank | .count=>.count | .rev=>.rev | .out=>if mark then .marks else .box
def parseLayout (mark:Bool):Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot mark,by intro a b h;cases mark <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def bitmapSlot (remove:Bool):Bitmap.Bank→Bank
  | .left=>if remove then .remaining else .current
  | .right=>if remove then .marks else .box
  | .rev=>.maskRev
  | .out=>if remove then .nextRemaining else .nextBox
def bitmapLayout (remove:Bool):Layout Bitmap.Alphabet Alphabet:=
  ⟨⟨bitmapSlot remove,by intro a b h;cases remove <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

def parseNext (mark:Bool) (_:Register):Phase:=
  if mark then .bitmap false (.first .union) else .parse true (.length false)
def bitmapNext (remove:Bool) (_:Register):Phase:=
  if remove then .done else .bitmap true (.first .remove)

def machine : Phase→Stmt
  | .scan p=>relocate scanLayout Phase.scan (fun _=>.parse false (.length false)) (BestScan.machine p)
  | .parse m p=>relocate (parseLayout m) (Phase.parse m) (parseNext m) (FieldParse.machine p)
  | .bitmap m p=>relocate (bitmapLayout m) (Phase.bitmap m) (bitmapNext m) (Bitmap.machine p)
  | .done=>.halt

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | scan p=>rw [machine,relocate_calls];exact BestScan.stack_calls p
  | parse m p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | bitmap m p=>rw [machine,relocate_calls];exact (Bitmap.stack_calls p).trans (by decide)
  | done=>decide

def owners (scan:BestScan.Bank→List Bool) (box marks current remaining nextBox nextRemaining:List Bool):
    (k:Bank)→List (Alphabet k)
  | .scan k=>scan k | .box=>box | .marks=>marks | .current=>current | .remaining=>remaining
  | .nextBox=>nextBox | .nextRemaining=>nextRemaining | _=>[]

def state (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩

/-- Same child execution with a literal final parent memory image, proved
from the exact projection and preserved disjoint frame. -/
theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start (state (some (tag q)) start.var a))
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n (state (some (tag q)) start.var a) (state (some (finish v)) v b) := by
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

def payload (box marks:List Bool):List Bool:=FieldParse.wire box++FieldParse.wire marks

def finalScan (w:ℕ) (a:BestScan.Record) (tail:List Bool):BestScan.Bank→List Bool:=
  BestScan.clean [] (Function.update (BestLoad.word w a) .payload tail) (fun _=>[])

def input (u:ℕ) (a:BestScan.Record) (bs:List BestScan.Record) (current remaining:List Bool):Cfg:=
  state (some (.scan (.next false))) none
    (owners (BestScan.clean (BestScan.scanWire u a bs) (fun _=>[]) (fun _=>[])) [] [] current remaining [] [])

theorem scanRun (u M:ℕ) (a:BestScan.Record) (bs:List BestScan.Record) (current remaining:List Bool)
    (ha:BestScan.Good u M a) (hbs:∀b∈bs,BestScan.Good u M b) :
    ∃ n≤BestScan.scanClock u M bs.length,Ticks (TM2.step machine) n (input u a bs current remaining)
      (state (some (.parse false (.length false))) (some false)
        (owners (BestScan.clean [] (BestLoad.word (2*u+1) (bs.foldl BestScan.pick a)) (fun _=>[]))
          [] [] current remaining [] [])) := by
  obtain ⟨n,hn,h⟩:=BestScan.encoded_scan u M a bs ha hbs
  refine ⟨n,hn,?_⟩
  apply liftExact scanLayout Phase.scan (fun _=>.parse false (.length false)) BestScan.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k
    change List.map id _ = _
    rw [List.map_id]
    rfl
  · funext k
    change List.map id _ = _
    rw [List.map_id]
    rfl
  · intro k hk
    cases k with
    | scan k=>exact (hk k rfl).elim
    | _=>rfl


theorem finalScan_payload (w:ℕ) (a:BestScan.Record) :
    finalScan w a a.payload=BestScan.clean [] (BestLoad.word w a) (fun _=>[]) := by
  unfold finalScan
  have h:Function.update (BestLoad.word w a) BestLoad.Field.payload a.payload=BestLoad.word w a := by
    funext f;cases f <;> rfl
  rw [h]

theorem parseBoxRun (w:ℕ) (a:BestScan.Record) (box marks current remaining:List Bool) :
    Ticks (TM2.step machine) (4*box.length+4)
      (state (some (.parse false (.length false))) (some false)
        (owners (finalScan w a (payload box marks)) [] [] current remaining [] []))
      (state (some (.parse true (.length false))) none
        (owners (finalScan w a (FieldParse.wire marks)) box [] current remaining [] [])) := by
  have h:=FieldParse.encoded_forward_field box (FieldParse.wire marks) (some false)
  apply liftExact (parseLayout false) (Phase.parse false) (parseNext false) FieldParse.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | scan k=>cases k with
      | record fresh f=>cases fresh <;> cases f <;> first | rfl | exact (hj .stream rfl).elim
      | _=>rfl
    | box=>exact (hj .out rfl).elim
    | _=>rfl

theorem parseMarksRun (w:ℕ) (a:BestScan.Record) (box marks current remaining:List Bool) :
    Ticks (TM2.step machine) (4*marks.length+4)
      (state (some (.parse true (.length false))) none
        (owners (finalScan w a (FieldParse.wire marks)) box [] current remaining [] []))
      (state (some (.bitmap false (.first .union))) none
        (owners (finalScan w a []) box marks current remaining [] [])) := by
  have h:=FieldParse.encoded_forward_field marks [] none
  simp only [List.append_nil] at h
  apply liftExact (parseLayout true) (Phase.parse true) (parseNext true) FieldParse.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | scan k=>cases k with
      | record fresh f=>cases fresh <;> cases f <;> first | rfl | exact (hj .stream rfl).elim
      | _=>rfl
    | marks=>exact (hj .out rfl).elim
    | _=>rfl

theorem unionRun (w:ℕ) (a:BestScan.Record) (box marks current remaining:List Bool)
    (hsize:current.length=box.length) :
    Ticks (TM2.step machine) (3*current.length+3)
      (state (some (.bitmap false (.first .union))) none
        (owners (finalScan w a []) box marks current remaining [] []))
      (state (some (.bitmap true (.first .remove))) none
        (owners (finalScan w a []) [] marks [] remaining (List.zipWith (Bitmap.bitOp .union) current box) [])) := by
  have h:=Bitmap.encoded_mask .union current box hsize none
  apply liftExact (bitmapLayout false) (Phase.bitmap false) (bitmapNext false) Bitmap.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | box=>exact (hj .right rfl).elim
    | current=>exact (hj .left rfl).elim
    | nextBox=>exact (hj .out rfl).elim
    | _=>rfl

theorem removeRun (w:ℕ) (a:BestScan.Record) (marks remaining nextBox:List Bool)
    (hsize:remaining.length=marks.length) :
    Ticks (TM2.step machine) (3*remaining.length+3)
      (state (some (.bitmap true (.first .remove))) none
        (owners (finalScan w a []) [] marks [] remaining nextBox []))
      (state (some .done) none
        (owners (finalScan w a []) [] [] [] [] nextBox (List.zipWith (Bitmap.bitOp .remove) remaining marks))) := by
  have h:=Bitmap.encoded_mask .remove remaining marks hsize none
  apply liftExact (bitmapLayout true) (Phase.bitmap true) (bitmapNext true) Bitmap.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | remaining=>exact (hj .left rfl).elim
    | marks=>exact (hj .right rfl).elim
    | nextRemaining=>exact (hj .out rfl).elim
    | _=>rfl

def roundClock (u M count K C:ℕ):ℕ:=BestScan.scanClock u M count+7*K+7*C+15

theorem encoded_round (u M:ℕ) (a:BestScan.Record) (bs:List BestScan.Record)
    (current remaining box marks:List Bool)
    (ha:BestScan.Good u M a) (hbs:∀b∈bs,BestScan.Good u M b)
    (hsel:(bs.foldl BestScan.pick a).payload=payload box marks)
    (hb:current.length=box.length) (hm:remaining.length=marks.length) :
    ∃n≤roundClock u M bs.length current.length remaining.length,
      Ticks (TM2.step machine) n (input u a bs current remaining)
        (state none none (owners (finalScan (2*u+1) (bs.foldl BestScan.pick a) []) [] [] [] []
          (List.zipWith (Bitmap.bitOp .union) current box)
          (List.zipWith (Bitmap.bitOp .remove) remaining marks))) := by
  let best:=bs.foldl BestScan.pick a
  obtain ⟨n,hn,h1⟩:=scanRun u M a bs current remaining ha hbs
  have h2:=parseBoxRun (2*u+1) best box marks current remaining
  rw [←hsel,finalScan_payload] at h2
  have h3:=parseMarksRun (2*u+1) best box marks current remaining
  have h4:=unionRun (2*u+1) best box marks current remaining hb
  have h5:=removeRun (2*u+1) best marks remaining (List.zipWith (Bitmap.bitOp .union) current box) hm
  let fin:=owners (finalScan (2*u+1) best []) [] [] [] []
    (List.zipWith (Bitmap.bitOp .union) current box) (List.zipWith (Bitmap.bitOp .remove) remaining marks)
  have h6:TM2.step machine (state (some .done) none fin)=some (state none none fin):=rfl
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) (ticks_one h6)⟩
  unfold roundClock
  omega


def inputSize (u M count K C:ℕ):ℕ:=(count+1)*(4*(2*u+1)+2*M+4)+1+K+C

theorem input_bound (u M:ℕ) (a:BestScan.Record) (bs:List BestScan.Record) (current remaining:List Bool)
    (ha:BestScan.Good u M a) (hbs:∀b∈bs,BestScan.Good u M b) :
    Bounded (input u a bs current remaining).stk (inputSize u M bs.length current.length remaining.length) := by
  have hsize:=BestScan.recordsWire_length (2*u+1) M (a::bs) (by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha.2.2.2
    · exact (hbs b hb).2.2.2)
  intro k
  cases k with
  | scan k=>
    cases k with
    | stream=>
      change (BestScan.scanWire u a bs).length≤_
      unfold BestScan.scanWire inputSize
      rw [List.length_cons] at hsize
      omega
    | record s f=>cases s <;> simp [input,state,owners,BestScan.clean]
    | _=>simp [input,state,owners,BestScan.clean]
  | current=>simp [input,state,owners,inputSize];omega
  | remaining=>simp [input,state,owners,inputSize]
  | _=>simp [input,state,owners]

def ordinaryClock (u M count K C:ℕ):ℕ:=
  let n:=roundClock u M count K C
  n*(1+3*(2*(inputSize u M count K C+3*n)+3))

theorem encoded_round_one_tape (u M:ℕ) (a:BestScan.Record) (bs:List BestScan.Record)
    (current remaining box marks:List Bool)
    (ha:BestScan.Good u M a) (hbs:∀b∈bs,BestScan.Good u M b)
    (hsel:(bs.foldl BestScan.pick a).payload=payload box marks)
    (hb:current.length=box.length) (hm:remaining.length=marks.length) :
    ∃ z:TapeCfg Alphabet Phase Register,∃t≤ordinaryClock u M bs.length current.length remaining.length,
      TrCfg (state none none (owners (finalScan (2*u+1) (bs.foldl BestScan.pick a) []) [] [] [] []
          (List.zipWith (Bitmap.bitOp .union) current box)
          (List.zipWith (Bitmap.bitOp .remove) remaining marks))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputSize u M bs.length current.length remaining.length)
        (input u a bs current remaining)) z := by
  obtain ⟨n,hn,ht⟩:=encoded_round u M a bs current remaining box marks ha hbs hsel hb hm
  have hbound:=input_bound u M a bs current remaining ha hbs
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hbound) _ 3 hbound stack_calls
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.Round
