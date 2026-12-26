module
public import SharpSparseBases.AlgorithmMachineRound
import Mathlib.Tactic
/-! Actual repeated outer execution on serially framed candidate round
streams, with paid record-field draining and alternating physical mask
owners. The next round reads the previous physical union/residual, not
a supplied copy of the updated state. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RoundLoop
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | inner (b:Round.Bank) | queue | count | rev
deriving DecidableEq, Repr, Fintype
inductive Phase
  | next (side:Bool) | parse (side:Bool) (p:FieldParse.Phase)
  | run (side:Bool) (p:Round.Phase) | clear (side den:Bool) | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.next false⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def swapBank (side:Bool) (b:Round.Bank):Round.Bank:=
  if side then match b with
    | .current=>.nextBox | .nextBox=>.current
    | .remaining=>.nextRemaining | .nextRemaining=>.remaining
    | b=>b
  else b

theorem swap_involution (side:Bool) (k:Round.Bank):swapBank side (swapBank side k)=k:=by cases side <;> cases k <;> rfl

def runLayout (side:Bool):Layout Round.Alphabet Alphabet:=
  ⟨⟨fun k=>.inner (swapBank side k),by
    intro a b h
    have e:=congrArg (swapBank side) (Bank.inner.inj h)
    simpa only [swap_involution] using e⟩,fun _=>Equiv.refl Bool⟩
def parseSlot : FieldParse.Bank→Bank
  | .stream=>.queue | .count=>.count | .rev=>.rev | .out=>.inner (.scan .stream)
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def clearBank (den:Bool):Bank:=.inner (.scan (.record false (if den then .den else .num)))
def go (p:Phase):Stmt:=.goto fun _=>p

def machine : Phase→Stmt
  | .next side=>.pop .queue (fun _ b=>b) (.goto fun | some true=>.parse side (.length false) | _=>.done)
  | .parse side p=>relocate parseLayout (Phase.parse side) (fun _=>.run side (.scan (.next false))) (FieldParse.machine p)
  | .run side p=>relocate (runLayout side) (Phase.run side) (fun _=>.clear side false) (Round.machine p)
  | .clear side den=>.pop (clearBank den) (fun _ b=>b) (.branch Option.isSome
      (go (.clear side den)) (go (if den then .next (!side) else .clear side true)))
  | .done=>.halt

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | next s=>cases s <;> decide
  | parse s p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | run s p=>rw [machine,relocate_calls];exact Round.stack_calls p
  | clear s d=>cases s <;> cases d <;> decide
  | done=>decide

def owners (side:Bool) (inner:Round.Bank→List Bool) (queue count rev:List Bool):Bank→List Bool
  | .inner k=>inner (swapBank side k)
  | .queue=>queue | .count=>count | .rev=>rev

def state (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩

def cleanRound (stream current remaining:List Bool):Round.Bank→List Bool:=
  Round.owners (BestScan.clean stream (fun _=>[]) (fun _=>[])) [] [] current remaining [] []

def clean (side:Bool) (q:Option Phase) (r:Register) (queue current remaining:List Bool):Cfg:=
  state q r (owners side (cleanRound [] current remaining) queue [] [])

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

set_option linter.unusedSimpArgs false in
theorem nextStep (side:Bool) (r:Register) (queue current remaining:List Bool) :
    TM2.step machine (clean side (some (.next side)) r (true::queue) current remaining)=
      some (clean side (some (.parse side (.length false))) (some true) queue current remaining) := by
  simp [TM2.step,TM2.stepAux,machine,clean,state,owners,go,Function.update]
  funext k;cases k <;> rfl

theorem parseRun (side:Bool) (raw queue current remaining:List Bool) :
    Ticks (TM2.step machine) (4*raw.length+4)
      (clean side (some (.parse side (.length false))) (some true) (FieldParse.wire raw++queue) current remaining)
      (state (some (.run side (.scan (.next false)))) none (owners side (cleanRound raw current remaining) queue [] [])) := by
  have h:=FieldParse.encoded_forward_field raw queue (some true)
  apply liftExact parseLayout (Phase.parse side) (fun _=>.run side (.scan (.next false))) FieldParse.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k
    cases side <;> cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k
    cases side <;> cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases side <;> cases j with
    | inner k=>
      cases k with
      | scan k=>cases k with
        | stream=>exact (hj .out rfl).elim
        | record b f=>cases b <;> cases f <;> rfl
        | _=>rfl
      | _=>rfl
    | queue=>exact (hj .stream rfl).elim
    | _=>rfl

def dirtyRound (num den nextBox nextRemaining:List Bool):Round.Bank→List Bool:=
  Round.owners (BestScan.clean [] (fun f=>match f with | .num=>num | .den=>den | .payload=>[]) (fun _=>[])) [] [] [] [] nextBox nextRemaining

theorem dirtyRound_exact (w:ℕ) (a:BestScan.Record) (nextBox nextRemaining:List Bool) :
    dirtyRound (bits w a.num) (bits w a.den) nextBox nextRemaining =
      Round.owners (Round.finalScan w a []) [] [] [] [] nextBox nextRemaining := by
  funext k
  cases k with
  | scan k=>cases k with
    | record s f=>cases s <;> cases f <;> rfl
    | _=>rfl
  | _=>rfl

theorem runRound (side:Bool) (u M:ℕ) (a:BestScan.Record) (bs:List BestScan.Record)
    (current remaining box marks queue:List Bool)
    (ha:BestScan.Good u M a) (hbs:∀b∈bs,BestScan.Good u M b)
    (hsel:(bs.foldl BestScan.pick a).payload=Round.payload box marks)
    (hb:current.length=box.length) (hm:remaining.length=marks.length) :
    ∃ n≤Round.roundClock u M bs.length current.length remaining.length,
      Ticks (TM2.step machine) n
        (state (some (.run side (.scan (.next false)))) none (owners side (cleanRound (BestScan.scanWire u a bs) current remaining) queue [] []))
        (state (some (.clear side false)) none (owners side
          (dirtyRound (bits (2*u+1) (bs.foldl BestScan.pick a).num) (bits (2*u+1) (bs.foldl BestScan.pick a).den)
            (List.zipWith (Bitmap.bitOp .union) current box)
            (List.zipWith (Bitmap.bitOp .remove) remaining marks)) queue [] [])) := by
  obtain ⟨n,hn,h⟩:=Round.encoded_round u M a bs current remaining box marks ha hbs hsel hb hm
  refine ⟨n,hn,?_⟩
  apply liftExact (runLayout side) (Phase.run side) (fun _=>.clear side false) Round.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k
    change List.map id (cleanRound _ _ _ (swapBank side (swapBank side k)))=_
    rw [List.map_id,swap_involution]
    rfl
  · funext k
    change List.map id (dirtyRound _ _ _ _ (swapBank side (swapBank side k)))=_
    rw [List.map_id,swap_involution,dirtyRound_exact]
  · intro j hj
    cases j with
    | inner k=>exact (hj (swapBank side k) (by change Bank.inner k=Bank.inner (swapBank side (swapBank side k));rw [swap_involution])).elim
    | _=>rfl


def dirty (side:Bool) (q:Option Phase) (r:Register) (num den nextBox nextRemaining queue:List Bool):Cfg:=
  state q r (owners side (dirtyRound num den nextBox nextRemaining) queue [] [])

set_option linter.unusedSimpArgs false in
theorem clearNumStep (side x:Bool) (num den nextBox nextRemaining queue:List Bool) (r:Register) :
    TM2.step machine (dirty side (some (.clear side false)) r (x::num) den nextBox nextRemaining queue)=
      some (dirty side (some (.clear side false)) (some x) num den nextBox nextRemaining queue) := by
  cases side <;> simp [TM2.step,TM2.stepAux,machine,dirty,state,owners,dirtyRound,Round.owners,BestScan.clean,swapBank,clearBank,go,Function.update]
  all_goals
    funext k
    cases k with
    | inner k=>cases k with
      | scan k=>cases k with
        | record b f=>cases b <;> cases f <;> rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem clearDenStep (side x:Bool) (den nextBox nextRemaining queue:List Bool) (r:Register) :
    TM2.step machine (dirty side (some (.clear side true)) r [] (x::den) nextBox nextRemaining queue)=
      some (dirty side (some (.clear side true)) (some x) [] den nextBox nextRemaining queue) := by
  cases side <;> simp [TM2.step,TM2.stepAux,machine,dirty,state,owners,dirtyRound,Round.owners,BestScan.clean,swapBank,clearBank,go,Function.update]
  all_goals
    funext k
    cases k with
    | inner k=>cases k with
      | scan k=>cases k with
        | record b f=>cases b <;> cases f <;> rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem clearNumEnd (side:Bool) (den nextBox nextRemaining queue:List Bool) (r:Register) :
    TM2.step machine (dirty side (some (.clear side false)) r [] den nextBox nextRemaining queue)=
      some (dirty side (some (.clear side true)) none [] den nextBox nextRemaining queue) := by
  cases side <;> simp [TM2.step,TM2.stepAux,machine,dirty,state,owners,dirtyRound,Round.owners,BestScan.clean,swapBank,clearBank,go,Function.update]

theorem pingpong (side:Bool) (nextBox nextRemaining queue:List Bool) :
    owners side (dirtyRound [] [] nextBox nextRemaining) queue [] [] =
      owners (!side) (cleanRound [] nextBox nextRemaining) queue [] [] := by
  funext k
  cases side <;> cases k with
  | inner k=>cases k with
    | scan k=>cases k with
      | record b f=>cases b <;> cases f <;> rfl
      | _=>rfl
    | _=>rfl
  | _=>rfl

set_option linter.unusedSimpArgs false in
theorem clearDenEnd (side:Bool) (nextBox nextRemaining queue:List Bool) (r:Register) :
    TM2.step machine (dirty side (some (.clear side true)) r [] [] nextBox nextRemaining queue)=
      some (clean (!side) (some (.next (!side))) none queue nextBox nextRemaining) := by
  have h:TM2.step machine (dirty side (some (.clear side true)) r [] [] nextBox nextRemaining queue)=
      some (dirty side (some (.next (!side))) none [] [] nextBox nextRemaining queue) := by
    cases side <;> simp [TM2.step,TM2.stepAux,machine,dirty,state,owners,dirtyRound,Round.owners,BestScan.clean,swapBank,clearBank,go,Function.update]
  rw [h]
  unfold dirty clean
  rw [pingpong]

theorem clearNumRun (side:Bool) (num den nextBox nextRemaining queue:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) num.length
      (dirty side (some (.clear side false)) r num den nextBox nextRemaining queue)
      (dirty side (some (.clear side false)) z [] den nextBox nextRemaining queue) := by
  induction num generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (some x)
    exact ⟨z,by simpa [Nat.add_comm] using Ticks.cons (clearNumStep side x xs den nextBox nextRemaining queue r) h⟩

theorem clearDenRun (side:Bool) (den nextBox nextRemaining queue:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) den.length
      (dirty side (some (.clear side true)) r [] den nextBox nextRemaining queue)
      (dirty side (some (.clear side true)) z [] [] nextBox nextRemaining queue) := by
  induction den generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (some x)
    exact ⟨z,by simpa [Nat.add_comm] using Ticks.cons (clearDenStep side x xs nextBox nextRemaining queue r) h⟩

theorem clearRun (side:Bool) (num den nextBox nextRemaining queue:List Bool) :
    Ticks (TM2.step machine) (num.length+den.length+2)
      (dirty side (some (.clear side false)) none num den nextBox nextRemaining queue)
      (clean (!side) (some (.next (!side))) none queue nextBox nextRemaining) := by
  obtain ⟨z,h1⟩:=clearNumRun side num den nextBox nextRemaining queue none
  have h2:=ticks_one (clearNumEnd side den nextBox nextRemaining queue z)
  obtain ⟨z2,h3⟩:=clearDenRun side den nextBox nextRemaining queue none
  have h4:=ticks_one (clearDenEnd side nextBox nextRemaining queue z2)
  have H:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
  convert H using 1;omega

structure Entry where
  u:ℕ
  M:ℕ
  first:BestScan.Record
  rest:List BestScan.Record
  box:List Bool
  marks:List Bool

def entryWire (e:Entry):List Bool:=BestScan.scanWire e.u e.first e.rest

def Valid (e:Entry) (K C:ℕ):Prop:=
  BestScan.Good e.u e.M e.first ∧ (∀b∈e.rest,BestScan.Good e.u e.M b) ∧
  (e.rest.foldl BestScan.pick e.first).payload=Round.payload e.box e.marks ∧ e.box.length=K ∧ e.marks.length=C

def updateBox (e:Entry) (current:List Bool):List Bool:=List.zipWith (Bitmap.bitOp .union) current e.box
def updateRemaining (e:Entry) (remaining:List Bool):List Bool:=List.zipWith (Bitmap.bitOp .remove) remaining e.marks

def oneClock (e:Entry) (K C:ℕ):ℕ:=
  1+4*(entryWire e).length+4+Round.roundClock e.u e.M e.rest.length K C+2*(2*e.u+1)+2

theorem oneRound (side:Bool) (e:Entry) (queue current remaining:List Bool)
    (he:Valid e current.length remaining.length) :
    ∃n≤oneClock e current.length remaining.length,
      Ticks (TM2.step machine) n
        (clean side (some (.next side)) none (true::(FieldParse.wire (entryWire e)++queue)) current remaining)
        (clean (!side) (some (.next (!side))) none queue (updateBox e current) (updateRemaining e remaining)) := by
  have h1:=ticks_one (nextStep side none (FieldParse.wire (entryWire e)++queue) current remaining)
  have h2:=parseRun side (entryWire e) queue current remaining
  obtain ⟨n,hn,h3⟩:=runRound side e.u e.M e.first e.rest current remaining e.box e.marks queue he.1 he.2.1 he.2.2.1 he.2.2.2.1.symm he.2.2.2.2.symm
  have h4:=clearRun side (bits (2*e.u+1) (e.rest.foldl BestScan.pick e.first).num)
    (bits (2*e.u+1) (e.rest.foldl BestScan.pick e.first).den) (updateBox e current) (updateRemaining e remaining) queue
  have h:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
  refine ⟨_,?_,h⟩
  simp [oneClock,bits_length]
  omega

def queueWire : List Entry→List Bool
  | []=>[false]
  | e::es=>true::FieldParse.wire (entryWire e)++queueWire es

def allClock (K C:ℕ) (es:List Entry):ℕ:=es.foldr (fun e n=>oneClock e K C+n) 0

def sideAfter (side:Bool) : List Entry→Bool
  | []=>side
  | _::es=>sideAfter (!side) es

def boxAfter (current:List Bool) (es:List Entry):List Bool:=es.foldl (fun c e=>updateBox e c) current
def remainingAfter (remaining:List Bool) (es:List Entry):List Bool:=es.foldl (fun c e=>updateRemaining e c) remaining

theorem allRounds (side:Bool) (es:List Entry) (current remaining:List Bool)
    (h:∀e∈es,Valid e current.length remaining.length) :
    ∃n≤allClock current.length remaining.length es,
      Ticks (TM2.step machine) n
        (clean side (some (.next side)) none (queueWire es) current remaining)
        (clean (sideAfter side es) (some (.next (sideAfter side es))) none [false]
          (boxAfter current es) (remainingAfter remaining es)) := by
  induction es generalizing side current remaining with
  | nil=>exact ⟨0,by simp [allClock],.nil _⟩
  | cons e es ih=>
    have he:=h e (by simp)
    obtain ⟨n,hn,h1⟩:=oneRound side e (queueWire es) current remaining he
    have hb:(updateBox e current).length=current.length:=by simp [updateBox,List.length_zipWith,he.2.2.2.1]
    have hm:(updateRemaining e remaining).length=remaining.length:=by simp [updateRemaining,List.length_zipWith,he.2.2.2.2]
    obtain ⟨m,hm',h2⟩:=ih (!side) (updateBox e current) (updateRemaining e remaining) (by
      rw [hb,hm]
      intro t ht
      exact h t (by simp [ht]))
    rw [hb,hm] at hm'
    refine ⟨n+m,?_,ticks_join h1 h2⟩
    change n+m≤oneClock e current.length remaining.length+allClock current.length remaining.length es
    omega

set_option linter.unusedSimpArgs false in
theorem nextEnd (side:Bool) (current remaining:List Bool) :
    TM2.step machine (clean side (some (.next side)) none [false] current remaining)=
      some (clean side (some .done) (some false) [] current remaining) := by
  simp [TM2.step,TM2.stepAux,machine,clean,state,owners,Function.update]
  funext k;cases k <;> rfl

theorem encoded_rounds (side:Bool) (es:List Entry) (current remaining:List Bool)
    (h:∀e∈es,Valid e current.length remaining.length) :
    ∃n≤allClock current.length remaining.length es+2,
      Ticks (TM2.step machine) n
        (clean side (some (.next side)) none (queueWire es) current remaining)
        (clean (sideAfter side es) none (some false) [] (boxAfter current es) (remainingAfter remaining es)) := by
  obtain ⟨n,hn,h1⟩:=allRounds side es current remaining h
  have h2:=ticks_one (nextEnd (sideAfter side es) (boxAfter current es) (remainingAfter remaining es))
  have h3:TM2.step machine (clean (sideAfter side es) (some .done) (some false) [] (boxAfter current es) (remainingAfter remaining es))=
      some (clean (sideAfter side es) none (some false) [] (boxAfter current es) (remainingAfter remaining es)):=rfl
  refine ⟨_,?_,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩
  omega


def roundLimit (U M T W K C:ℕ):ℕ:=
  1+4*W+4+Round.roundClock U M T K C+2*(2*U+1)+2

theorem oneClock_le (e:Entry) (U M T W K C:ℕ)
    (hu:e.u≤U) (hm:e.M≤M) (ht:e.rest.length≤T) (hw:(entryWire e).length≤W) :
    oneClock e K C≤roundLimit U M T W K C := by
  unfold oneClock roundLimit Round.roundClock BestScan.scanClock BestScan.oneStepClock
  gcongr

theorem allClock_le (es:List Entry) (U M T W K C:ℕ)
    (h:∀e∈es,e.u≤U ∧ e.M≤M ∧ e.rest.length≤T ∧ (entryWire e).length≤W) :
    allClock K C es≤es.length*roundLimit U M T W K C := by
  induction es with
  | nil=>simp [allClock]
  | cons e es ih=>
    obtain ⟨hu,hm,ht,hw⟩:=h e (by simp)
    have h1:=oneClock_le e U M T W K C hu hm ht hw
    have h2:=ih (fun e he=>h e (by simp [he]))
    change oneClock e K C+allClock K C es≤(es.length+1)*roundLimit U M T W K C
    rw [Nat.add_mul,one_mul]
    omega

def inputSize (es:List Entry) (current remaining:List Bool):ℕ:=
  (queueWire es).length+current.length+remaining.length

set_option linter.unusedTactic false in
theorem input_bound (side:Bool) (es:List Entry) (current remaining:List Bool) :
    Bounded (clean side (some (.next side)) none (queueWire es) current remaining).stk (inputSize es current remaining) := by
  intro k
  cases side <;> cases k with
  | inner k=>cases k with
    | scan k=>cases k with
      | record s f=>cases s <;> simp [clean,state,owners,swapBank,cleanRound,Round.owners,BestScan.clean]
      | _=>simp [clean,state,owners,swapBank,cleanRound,Round.owners,BestScan.clean]
    | _=>simp [clean,state,owners,swapBank,cleanRound,Round.owners,inputSize] <;> omega
  | queue=>simp [clean,state,owners,inputSize];omega
  | _=>simp [clean,state,owners,inputSize]

def ordinaryClock (U M T W K C count size:ℕ):ℕ:=
  let n:=count*roundLimit U M T W K C+2
  n*(1+3*(2*(size+3*n)+3))

theorem encoded_rounds_one_tape (side:Bool) (es:List Entry) (current remaining:List Bool)
    (U M T W:ℕ)
    (h:∀e∈es,Valid e current.length remaining.length)
    (hprice:∀e∈es,e.u≤U ∧ e.M≤M ∧ e.rest.length≤T ∧ (entryWire e).length≤W) :
    ∃ z:TapeCfg Alphabet Phase Register,
      ∃t≤ordinaryClock U M T W current.length remaining.length es.length (inputSize es current remaining),
      TrCfg (clean (sideAfter side es) none (some false) [] (boxAfter current es) (remainingAfter remaining es)) z ∧
      Ticks (TM1.step (tr machine)) t
        (packedTape (inputSize es current remaining) (clean side (some (.next side)) none (queueWire es) current remaining)) z := by
  obtain ⟨n,hn,ht⟩:=encoded_rounds side es current remaining h
  have hb:=input_bound side es current remaining
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 3 hb stack_calls
  have hp:=allClock_le es U M T W current.length remaining.length hprice
  have hN:n≤es.length*roundLimit U M T W current.length remaining.length+2:=by omega
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hN (by omega)

end SharpSparseBases.Algorithm.Binary.RoundLoop
