module
public import SharpSparseBases.AlgorithmMachineDynamicRound
public import SharpSparseBases.AlgorithmMachineRoundLoop
import Mathlib.Tactic
/-! Actual feedback loop over framed generated-box lists. Each round
reads the preceding actual physical residual and recomputes all coverage,
costs, ratios and records; only the box lists are supplied. Alternating
bank layouts reuse the new residual and union mask, with paid clearing
of spent selected ratio fields and a paid literal record terminator. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DynamicLoop
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | inner (b:DynamicRound.Bank) | queue | count | rev
deriving DecidableEq, Repr, Fintype
inductive Phase | next (side:Bool) | parse (side:Bool) (p:FieldParse.Phase) | seed (side:Bool)
  | run (side:Bool) (p:DynamicRound.Phase) | clear (side den:Bool) | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.next false⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def swap (side:Bool) (b:DynamicRound.Bank):DynamicRound.Bank:=
  if side then
    match b with
    | .current=>.round .nextBox
    | .round .nextBox=>.current
    | .list (.child (.static .residual))=>.round .nextRemaining
    | .round .nextRemaining=>.list (.child (.static .residual))
    | b=>b
  else b

theorem swap_inv (side:Bool) (k:DynamicRound.Bank):swap side (swap side k)=k:=by
  cases side <;> cases k with
  | list b=>cases b with
    | child b=>cases b with
      | static f=>cases f <;> rfl
      | _=>rfl
    | _=>rfl
  | round b=>cases b <;> rfl
  | current=>rfl

def runLayout (side:Bool):Layout DynamicRound.Alphabet Alphabet:=
  ⟨⟨fun k=>.inner (swap side k),by
    intro a b h
    have H:=congrArg (swap side) (Bank.inner.inj h)
    simpa only [swap_inv] using H⟩,fun _=>Equiv.refl Bool⟩
def parseSlot:FieldParse.Bank→Bank
  | .stream=>.queue | .count=>.count | .rev=>.rev | .out=>.inner (.list .queue)
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def recordBank:Bank:=.inner DynamicRound.recordBank
def clearBank (den:Bool):Bank:=.inner (.round (.scan (.record false (if den then .den else .num))))
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next side=>.pop .queue (fun _ b=>b) (.goto fun | some true=>.parse side (.length false) | _=>.done)
  | .parse side p=>relocate parseLayout (Phase.parse side) (fun _=>.seed side) (FieldParse.machine p)
  | .seed side=>.push recordBank (fun _=>false) (go (.run side (.evaluate .next)))
  | .run side p=>relocate (runLayout side) (Phase.run side) (fun _=>.clear side false) (DynamicRound.machine p)
  | .clear side den=>.pop (clearBank den) (fun _ b=>b) (.branch Option.isSome (go (.clear side den))
      (go (if den then .next (!side) else .clear side true)))
  | .done=>.halt

theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | next h=>cases h <;> decide
  | parse s p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | seed s=>cases s <;> decide
  | run s p=>rw [machine,relocate_calls];exact DynamicRound.stack_calls p
  | clear s d=>cases s <;> cases d <;> decide
  | done=>decide

def owners (side:Bool) (inner:DynamicRound.Bank→List Bool) (queue:List Bool):Bank→List Bool
  | .inner k=>inner (swap side k) | .queue=>queue | _=>[]
def state (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩
def clean (side:Bool) (p:Option Phase) (r:Register) (current queue:List Bool) (static:TrialEvaluate.Field→List Bool):Cfg:=
  state p r (owners side (DynamicRound.base current [] [] static) queue)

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

set_option linter.unusedSimpArgs false in
theorem nextStep (side:Bool) (current queue:List Bool) (static:TrialEvaluate.Field→List Bool):
    TM2.step machine (clean side (some (.next side)) none current (true::queue) static)=
      some (clean side (some (.parse side (.length false))) (some true) current queue static):=by
  simp [TM2.step,TM2.stepAux,machine,clean,state,owners,Function.update]
  funext k;cases k <;> rfl

theorem parseRun (side:Bool) (current raw queue:List Bool) (static:TrialEvaluate.Field→List Bool):
    Ticks (TM2.step machine) (4*raw.length+4)
      (clean side (some (.parse side (.length false))) (some true) current (FieldParse.wire raw++queue) static)
      (state (some (.seed side)) none (owners side (DynamicRound.base current [] raw static) queue)) := by
  have h:=FieldParse.encoded_forward_field raw queue (some true)
  apply liftExact parseLayout (Phase.parse side) (fun _=>.seed side) FieldParse.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases side <;> cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases side <;> cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases side <;> cases j with
    | inner b=>cases b with
      | list b=>cases b with
        | queue=>exact (hj .out rfl).elim
        | child b=>cases b with
          | static f=>cases f <;> rfl
          | build b=>cases b <;> rfl
          | _=>rfl
        | _=>rfl
      | round b=>cases b <;> rfl
      | current=>rfl
    | queue=>exact (hj .stream rfl).elim
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem seedStep (side:Bool) (current raw queue:List Bool) (static:TrialEvaluate.Field→List Bool):
    TM2.step machine (state (some (.seed side)) none (owners side (DynamicRound.base current [] raw static) queue))=
      some (state (some (.run side (.evaluate .next))) none (owners side (DynamicRound.base current [false] raw static) queue)) := by
  simp [TM2.step,TM2.stepAux,machine,state,owners,go,Function.update]
  funext k
  cases side <;> cases k with
  | inner b=>cases b with
    | list b=>cases b with
      | child b=>cases b with
        | static f=>cases f <;> rfl
        | build b=>cases b <;> rfl
        | _=>rfl
      | _=>rfl
    | round b=>cases b <;> rfl
    | current=>rfl
  | _=>rfl

structure Entry where
  boxes:List (List Bool)
  first:BestScan.Record
  rest:List BestScan.Record
  box:List Bool
  marks:List Bool

def Valid (u M D:ℕ) (e:Entry) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request):Prop:=
  (∀b∈e.boxes,TrialList.Valid (2*u+1) D b residual weights requests) ∧
  TrialList.finalStream (2*u+1) D e.boxes residual [false] weights requests=BestScan.scanWire u e.first e.rest ∧
  BestScan.Good u M e.first ∧ (∀b∈e.rest,BestScan.Good u M b) ∧
  (e.rest.foldl BestScan.pick e.first).payload=Round.payload e.box e.marks ∧
  current.length=e.box.length ∧ residual.length=e.marks.length

def updateBox (e:Entry) (current:List Bool):List Bool:=List.zipWith (Bitmap.bitOp .union) current e.box
def updateResidual (e:Entry) (residual:List Bool):List Bool:=List.zipWith (Bitmap.bitOp .remove) residual e.marks

theorem dynamicRun (u M D:ℕ) (side:Bool) (e:Entry) (current residual queue:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:Valid u M D e current residual weights requests) :
    let static:=TrialEvaluate.staticWords (2*u+1) D weights requests residual
    ∃ n≤DynamicRound.clock u M D current.length residual.length e.boxes.length e.rest.length residual weights requests,
      Ticks (TM2.step machine) n
        (state (some (.run side (.evaluate .next))) none
          (owners side (DynamicRound.base current [false] (TrialList.queueWire e.boxes) static) queue))
        (state (some (.clear side false)) none
          (owners side (DynamicRound.terminalOwners (2*u+1) (e.rest.foldl BestScan.pick e.first)
             (updateBox e current) (updateResidual e residual) static) queue)) := by
  intro static
  obtain ⟨hv,hs,ha,hbs,hspec,hb,hm⟩:=h
  obtain ⟨n,hn,ht⟩:=DynamicRound.encoded_dynamic_round u M D e.boxes current residual e.box e.marks weights requests
    e.first e.rest hv hs ha hbs hspec hb hm
  refine ⟨n,hn,?_⟩
  apply liftExact (runLayout side) (Phase.run side) (fun _=>.clear side false) DynamicRound.machine (fun _=>rfl) ht
  · refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id (DynamicRound.base _ _ _ _ (swap side (swap side k)))=_
    rw [List.map_id,swap_inv]
    rfl
  · funext k
    change List.map id (DynamicRound.terminalOwners _ _ _ _ _ (swap side (swap side k)))=_
    rw [List.map_id,swap_inv]
    rfl
  · intro j hj
    cases j with
    | inner k=>exact (hj (swap side k) (by change Bank.inner k=Bank.inner (swap side (swap side k));rw [swap_inv])).elim
    | _=>rfl


def dirtyInner (num den nextBox nextResidual:List Bool) (static:TrialEvaluate.Field→List Bool):DynamicRound.Bank→List Bool
  | .list (.child (.static .residual))=>[]
  | .list (.child (.static f))=>static f
  | .round b=>RoundLoop.dirtyRound num den nextBox nextResidual b
  | _=>[]

theorem dirtyInner_exact (w:ℕ) (a:BestScan.Record) (nextBox nextResidual:List Bool) (static:TrialEvaluate.Field→List Bool):
    dirtyInner (bits w a.num) (bits w a.den) nextBox nextResidual static=
      DynamicRound.terminalOwners w a nextBox nextResidual static := by
  funext k
  cases k with
  | round b=>
    exact congrFun (RoundLoop.dirtyRound_exact w a nextBox nextResidual) b
  | list b=>cases b with
    | child b=>cases b with
      | static f=>cases f <;> rfl
      | _=>rfl
    | _=>rfl
  | _=>rfl

def dirty (side:Bool) (p:Option Phase) (r:Register) (num den nextBox nextResidual queue:List Bool) (static:TrialEvaluate.Field→List Bool):Cfg:=
  state p r (owners side (dirtyInner num den nextBox nextResidual static) queue)

set_option linter.unusedSimpArgs false in
theorem clearNumStep (side x:Bool) (num den nextBox nextResidual queue:List Bool) (static:TrialEvaluate.Field→List Bool) (r:Register):
    TM2.step machine (dirty side (some (.clear side false)) r (x::num) den nextBox nextResidual queue static)=
      some (dirty side (some (.clear side false)) (some x) num den nextBox nextResidual queue static) := by
  cases side <;> simp [TM2.step,TM2.stepAux,machine,dirty,state,owners,dirtyInner,RoundLoop.dirtyRound,Round.owners,BestScan.clean,swap,clearBank,go,Function.update]
  all_goals
    funext k
    cases k with
    | inner k=>cases k with
      | round b=>cases b with
        | scan b=>cases b with
          | record s f=>cases s <;> cases f <;> rfl
          | _=>rfl
        | _=>rfl
      | list b=>cases b with
        | child b=>cases b with
          | static f=>cases f <;> rfl
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem clearDenStep (side x:Bool) (den nextBox nextResidual queue:List Bool) (static:TrialEvaluate.Field→List Bool) (r:Register):
    TM2.step machine (dirty side (some (.clear side true)) r [] (x::den) nextBox nextResidual queue static)=
      some (dirty side (some (.clear side true)) (some x) [] den nextBox nextResidual queue static) := by
  cases side <;> simp [TM2.step,TM2.stepAux,machine,dirty,state,owners,dirtyInner,RoundLoop.dirtyRound,Round.owners,BestScan.clean,swap,clearBank,go,Function.update]
  all_goals
    funext k
    cases k with
    | inner k=>cases k with
      | round b=>cases b with
        | scan b=>cases b with
          | record s f=>cases s <;> cases f <;> rfl
          | _=>rfl
        | _=>rfl
      | list b=>cases b with
        | child b=>cases b with
          | static f=>cases f <;> rfl
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem clearNumEnd (side:Bool) (den nextBox nextResidual queue:List Bool) (static:TrialEvaluate.Field→List Bool) (r:Register):
    TM2.step machine (dirty side (some (.clear side false)) r [] den nextBox nextResidual queue static)=
      some (dirty side (some (.clear side true)) none [] den nextBox nextResidual queue static) := by
  cases side <;> simp [TM2.step,TM2.stepAux,machine,dirty,state,owners,dirtyInner,RoundLoop.dirtyRound,Round.owners,BestScan.clean,swap,clearBank,go,Function.update]

theorem pingpong (side:Bool) (nextBox nextResidual queue:List Bool) (static:TrialEvaluate.Field→List Bool):
    owners side (dirtyInner [] [] nextBox nextResidual static) queue=
      owners (!side) (DynamicRound.base nextBox [] [] (Function.update static .residual nextResidual)) queue := by
  funext k
  cases side <;> cases k with
  | inner b=>cases b with
    | list b=>cases b with
      | child b=>cases b with
        | static f=>cases f <;> rfl
        | build b=>cases b <;> rfl
        | _=>rfl
      | _=>rfl
    | round b=>cases b with
      | scan b=>cases b with
        | record s f=>cases s <;> cases f <;> rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl
  | _=>rfl

set_option linter.unusedSimpArgs false in
theorem clearDenEnd (side:Bool) (nextBox nextResidual queue:List Bool) (static:TrialEvaluate.Field→List Bool) (r:Register):
    TM2.step machine (dirty side (some (.clear side true)) r [] [] nextBox nextResidual queue static)=
      some (clean (!side) (some (.next (!side))) none nextBox queue (Function.update static .residual nextResidual)) := by
  have h:TM2.step machine (dirty side (some (.clear side true)) r [] [] nextBox nextResidual queue static)=
      some (dirty side (some (.next (!side))) none [] [] nextBox nextResidual queue static) := by
    cases side <;> simp [TM2.step,TM2.stepAux,machine,dirty,state,owners,dirtyInner,RoundLoop.dirtyRound,Round.owners,BestScan.clean,swap,clearBank,go,Function.update]
  rw [h]
  unfold dirty clean
  rw [pingpong]

theorem clearNumRun (side:Bool) (num den nextBox nextResidual queue:List Bool) (static:TrialEvaluate.Field→List Bool) (r:Register):
    ∃ z,Ticks (TM2.step machine) num.length
      (dirty side (some (.clear side false)) r num den nextBox nextResidual queue static)
      (dirty side (some (.clear side false)) z [] den nextBox nextResidual queue static) := by
  induction num generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (some x)
    exact ⟨z,by simpa [Nat.add_comm] using Ticks.cons (clearNumStep side x xs den nextBox nextResidual queue static r) h⟩

theorem clearDenRun (side:Bool) (den nextBox nextResidual queue:List Bool) (static:TrialEvaluate.Field→List Bool) (r:Register):
    ∃ z,Ticks (TM2.step machine) den.length
      (dirty side (some (.clear side true)) r [] den nextBox nextResidual queue static)
      (dirty side (some (.clear side true)) z [] [] nextBox nextResidual queue static) := by
  induction den generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (some x)
    exact ⟨z,by simpa [Nat.add_comm] using Ticks.cons (clearDenStep side x xs nextBox nextResidual queue static r) h⟩

theorem clearRun (side:Bool) (num den nextBox nextResidual queue:List Bool) (static:TrialEvaluate.Field→List Bool):
    Ticks (TM2.step machine) (num.length+den.length+2)
      (dirty side (some (.clear side false)) none num den nextBox nextResidual queue static)
      (clean (!side) (some (.next (!side))) none nextBox queue (Function.update static .residual nextResidual)) := by
  obtain ⟨z,h1⟩:=clearNumRun side num den nextBox nextResidual queue static none
  have h2:=ticks_one (clearNumEnd side den nextBox nextResidual queue static z)
  obtain ⟨z2,h3⟩:=clearDenRun side den nextBox nextResidual queue static none
  have h4:=ticks_one (clearDenEnd side nextBox nextResidual queue static z2)
  have H:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
  convert H using 1;omega

theorem static_update (w D:ℕ) (weights:List ℕ) (requests:List Recount.Request) (r r':List Bool) :
    Function.update (TrialEvaluate.staticWords w D weights requests r) .residual r'=
      TrialEvaluate.staticWords w D weights requests r' := by funext f;cases f <;> rfl

def oneClock (u M D:ℕ) (e:Entry) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request):ℕ:=
  1+4*(TrialList.queueWire e.boxes).length+4+1+
    DynamicRound.clock u M D current.length residual.length e.boxes.length e.rest.length residual weights requests+2*(2*u+1)+2

theorem oneRound (u M D:ℕ) (side:Bool) (e:Entry) (current residual queue:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (he:Valid u M D e current residual weights requests) :
    let static:=TrialEvaluate.staticWords (2*u+1) D weights requests residual
    ∃ n≤oneClock u M D e current residual weights requests,
      Ticks (TM2.step machine) n
        (clean side (some (.next side)) none current (true::(FieldParse.wire (TrialList.queueWire e.boxes)++queue)) static)
        (clean (!side) (some (.next (!side))) none (updateBox e current) queue
          (TrialEvaluate.staticWords (2*u+1) D weights requests (updateResidual e residual))) := by
  intro static
  have h1:=ticks_one (nextStep side current (FieldParse.wire (TrialList.queueWire e.boxes)++queue) static)
  have h2:=parseRun side current (TrialList.queueWire e.boxes) queue static
  have h3:=ticks_one (seedStep side current (TrialList.queueWire e.boxes) queue static)
  obtain ⟨n,hn,h4⟩:=dynamicRun u M D side e current residual queue weights requests he
  have h5:=clearRun side (bits (2*u+1) (e.rest.foldl BestScan.pick e.first).num)
    (bits (2*u+1) (e.rest.foldl BestScan.pick e.first).den) (updateBox e current) (updateResidual e residual) queue static
  have h5':Ticks (TM2.step machine) (2*(2*u+1)+2)
      (state (some (.clear side false)) none (owners side (DynamicRound.terminalOwners (2*u+1) (e.rest.foldl BestScan.pick e.first)
        (updateBox e current) (updateResidual e residual) static) queue))
      (clean (!side) (some (.next (!side))) none (updateBox e current) queue
        (TrialEvaluate.staticWords (2*u+1) D weights requests (updateResidual e residual))) :=by
    unfold dirty at h5
    rw [dirtyInner_exact,static_update] at h5
    simp only [bits_length] at h5
    convert h5 using 1;omega
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5'⟩
  unfold oneClock
  omega

def queueWire : List Entry→List Bool
  | []=>[false]
  | e::es=>true::FieldParse.wire (TrialList.queueWire e.boxes)++queueWire es

def validTrace (u M D:ℕ) (weights:List ℕ) (requests:List Recount.Request) :
    List Entry→List Bool→List Bool→Prop
  | [],_,_=>True
  | e::es,current,residual=>Valid u M D e current residual weights requests ∧
      validTrace u M D weights requests es (updateBox e current) (updateResidual e residual)

def traceClock (u M D:ℕ) (weights:List ℕ) (requests:List Recount.Request) :
    List Entry→List Bool→List Bool→ℕ
  | [],_,_=>0
  | e::es,current,residual=>oneClock u M D e current residual weights requests+
      traceClock u M D weights requests es (updateBox e current) (updateResidual e residual)

def sideAfter (side:Bool):List Entry→Bool
  | []=>side
  | _::es=>sideAfter (!side) es
def boxAfter (current:List Bool) (es:List Entry):List Bool:=es.foldl (fun c e=>updateBox e c) current
def residualAfter (residual:List Bool) (es:List Entry):List Bool:=es.foldl (fun c e=>updateResidual e c) residual

theorem allRounds (u M D:ℕ) (side:Bool) (es:List Entry) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:validTrace u M D weights requests es current residual) :
    ∃ n≤traceClock u M D weights requests es current residual,
      Ticks (TM2.step machine) n
        (clean side (some (.next side)) none current (queueWire es) (TrialEvaluate.staticWords (2*u+1) D weights requests residual))
        (clean (sideAfter side es) (some (.next (sideAfter side es))) none (boxAfter current es) [false]
          (TrialEvaluate.staticWords (2*u+1) D weights requests (residualAfter residual es))) := by
  induction es generalizing side current residual with
  | nil=>exact ⟨0,by simp [traceClock],.nil _⟩
  | cons e es ih=>
    obtain ⟨he,htail⟩:=h
    obtain ⟨n,hn,h1⟩:=oneRound u M D side e current residual (queueWire es) weights requests he
    obtain ⟨m,hm,h2⟩:=ih (!side) (updateBox e current) (updateResidual e residual) htail
    refine ⟨n+m,?_,ticks_join h1 h2⟩
    change n+m≤oneClock u M D e current residual weights requests+traceClock u M D weights requests es (updateBox e current) (updateResidual e residual)
    omega

set_option linter.unusedSimpArgs false in
theorem nextEnd (side:Bool) (current:List Bool) (static:TrialEvaluate.Field→List Bool) :
    TM2.step machine (clean side (some (.next side)) none current [false] static)=
      some (clean side (some .done) (some false) current [] static):=by
  simp [TM2.step,TM2.stepAux,machine,clean,state,owners,Function.update]
  funext k;cases k <;> rfl

theorem encoded_loop (u M D:ℕ) (side:Bool) (es:List Entry) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:validTrace u M D weights requests es current residual) :
    ∃ n≤traceClock u M D weights requests es current residual+2,
      Ticks (TM2.step machine) n
        (clean side (some (.next side)) none current (queueWire es) (TrialEvaluate.staticWords (2*u+1) D weights requests residual))
        (clean (sideAfter side es) none (some false) (boxAfter current es) []
          (TrialEvaluate.staticWords (2*u+1) D weights requests (residualAfter residual es))) := by
  obtain ⟨n,hn,h1⟩:=allRounds u M D side es current residual weights requests h
  have h2:=ticks_one (nextEnd (sideAfter side es) (boxAfter current es) (TrialEvaluate.staticWords (2*u+1) D weights requests (residualAfter residual es)))
  have h3:TM2.step machine (clean (sideAfter side es) (some .done) (some false) (boxAfter current es) [] (TrialEvaluate.staticWords (2*u+1) D weights requests (residualAfter residual es)))=
    some (clean (sideAfter side es) none (some false) (boxAfter current es) [] (TrialEvaluate.staticWords (2*u+1) D weights requests (residualAfter residual es))):=rfl
  refine ⟨_,?_,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩
  omega


def entryLimit (u M K C I W B T:ℕ):ℕ:=
  1+4*(B*(2*K+2)+1)+4+1+DynamicRound.limit u M K C I W B T K+2*(2*u+1)+2

theorem oneClock_le (u M D:ℕ) (e:Entry) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (B T:ℕ) (hK:current.length=weights.length) (hres:requests.length=residual.length)
    (he:Valid u M D e current residual weights requests) (hB:e.boxes.length≤B) (hT:e.rest.length≤T) :
    oneClock u M D e current residual weights requests≤entryLimit u M weights.length residual.length
      (Recount.recountWire requests).length (WeightScan.rawWeights (2*u+1) weights).length B T := by
  have hlen:∀b∈e.boxes,b.length=weights.length:=fun b hb=>(he.1 b hb).2.1
  have hq:=TrialList.queueWire_length e.boxes weights.length hlen
  have hp:=TrialEvaluate.clock_le (2*u+1) D weights.length weights requests residual hres
  have hp':TrialList.oneClock (2*u+1) D weights.length residual weights requests≤
      1+4*weights.length+4+TrialEvaluate.limit (2*u+1) weights.length residual.length
        (Recount.recountWire requests).length (WeightScan.rawWeights (2*u+1) weights).length := by
    unfold TrialList.oneClock;exact Nat.add_le_add_left hp _
  have hd:DynamicRound.clock u M D current.length residual.length e.boxes.length e.rest.length residual weights requests≤
      DynamicRound.limit u M weights.length residual.length (Recount.recountWire requests).length
        (WeightScan.rawWeights (2*u+1) weights).length B T weights.length:=by
    unfold DynamicRound.clock DynamicRound.limit TrialList.limit
    rw [hK]
    have h1:=Nat.mul_le_mul hB hp'
    have h2:Round.roundClock u M e.rest.length weights.length residual.length≤Round.roundClock u M T weights.length residual.length:=by
      unfold Round.roundClock BestScan.scanClock
      gcongr
    omega
  have hql:(TrialList.queueWire e.boxes).length≤B*(2*weights.length+2)+1:=by
    rw [hq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hB) 1
  unfold oneClock entryLimit
  omega

theorem traceClock_le (u M D:ℕ) (es:List Entry) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (B T:ℕ) (hK:current.length=weights.length) (hres:requests.length=residual.length)
    (he:validTrace u M D weights requests es current residual)
    (hprice:∀e∈es,e.boxes.length≤B ∧ e.rest.length≤T) :
    traceClock u M D weights requests es current residual≤es.length*entryLimit u M weights.length residual.length
      (Recount.recountWire requests).length (WeightScan.rawWeights (2*u+1) weights).length B T := by
  induction es generalizing current residual with
  | nil=>simp [traceClock]
  | cons e es ih=>
    obtain ⟨hv,ht⟩:=he
    have h1:=oneClock_le u M D e current residual weights requests B T hK hres hv (hprice e (by simp)).1 (hprice e (by simp)).2
    have hb:(updateBox e current).length=current.length:=by simp [updateBox,List.length_zipWith,←hv.2.2.2.2.2.1]
    have hm:(updateResidual e residual).length=residual.length:=by simp [updateResidual,List.length_zipWith,←hv.2.2.2.2.2.2]
    have h2:=ih (updateBox e current) (updateResidual e residual) (hb.trans hK) (hres.trans hm.symm) ht
      (fun e he=>hprice e (by simp [he]))
    rw [hm] at h2
    change oneClock u M D e current residual weights requests+
      traceClock u M D weights requests es (updateBox e current) (updateResidual e residual)≤_
    simp only [List.length_cons,Nat.add_mul,one_mul]
    omega

def inputSize (w K C I W Q:ℕ):ℕ:=Q+K+C+I+W+3*w

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem input_bound (u D:ℕ) (side:Bool) (es:List Entry) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request) :
    Bounded (clean side (some (.next side)) none current (queueWire es) (TrialEvaluate.staticWords (2*u+1) D weights requests residual)).stk
      (inputSize (2*u+1) current.length residual.length (Recount.recountWire requests).length
        (WeightScan.rawWeights (2*u+1) weights).length (queueWire es).length) := by
  intro k
  cases side <;> cases k with
  | inner b=>cases b with
    | list b=>cases b with
      | child b=>cases b with
        | static f=>cases f <;> simp [clean,state,owners,swap,DynamicRound.base,TrialList.owners,TrialEvaluate.initialOwners,
          TrialEvaluate.staticWords,inputSize,bits_length,List.length_reverse] <;> omega
        | build b=>cases b <;> simp [clean,state,owners,swap,DynamicRound.base,TrialList.owners,TrialEvaluate.initialOwners,inputSize]
        | _=>simp [clean,state,owners,swap,DynamicRound.base,TrialList.owners,TrialEvaluate.initialOwners,inputSize]
      | _=>simp [clean,state,owners,swap,DynamicRound.base,TrialList.owners,inputSize]
    | round b=>cases b <;> simp [clean,state,owners,swap,DynamicRound.base,TrialList.owners,TrialEvaluate.initialOwners,
        TrialEvaluate.staticWords,inputSize] <;> omega
    | current=>simp [clean,state,owners,swap,DynamicRound.base,inputSize] <;> omega
  | queue=>simp [clean,state,owners,inputSize];omega
  | _=>simp [clean,state,owners,inputSize]

def ordinaryClock (u M K C I W B T count Q:ℕ):ℕ:=
  let n:=count*entryLimit u M K C I W B T+2
  n*(1+4*(2*(inputSize (2*u+1) K C I W Q+4*n)+3))

theorem encoded_loop_one_tape (u M D:ℕ) (side:Bool) (es:List Entry) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (B T:ℕ) (hK:current.length=weights.length) (hres:requests.length=residual.length)
    (he:validTrace u M D weights requests es current residual) (hprice:∀e∈es,e.boxes.length≤B ∧ e.rest.length≤T) :
    let I:=(Recount.recountWire requests).length
    let W:=(WeightScan.rawWeights (2*u+1) weights).length
    let Q:=(queueWire es).length
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock u M current.length residual.length I W B T es.length Q,
      TrCfg (clean (sideAfter side es) none (some false) (boxAfter current es) []
          (TrialEvaluate.staticWords (2*u+1) D weights requests (residualAfter residual es))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputSize (2*u+1) current.length residual.length I W Q)
        (clean side (some (.next side)) none current (queueWire es) (TrialEvaluate.staticWords (2*u+1) D weights requests residual))) z := by
  intro I W Q
  obtain ⟨n,hn,ht⟩:=encoded_loop u M D side es current residual weights requests he
  have hb:=input_bound u D side es current residual weights requests
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 4 hb stack_calls
  have hL:=traceClock_le u M D es current residual weights requests B T hK hres he hprice
  rw [←hK] at hL
  have hN:n≤es.length*entryLimit u M current.length residual.length I W B T+2:=hn.trans (Nat.add_le_add_right hL 2)
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  dsimp [I,W,Q]
  change n≤es.length*entryLimit u M current.length residual.length (Recount.recountWire requests).length
    (WeightScan.rawWeights (2*u+1) weights).length B T+2 at hN
  exact Nat.mul_le_mul hN (by omega)

end SharpSparseBases.Algorithm.Binary.DynamicLoop
